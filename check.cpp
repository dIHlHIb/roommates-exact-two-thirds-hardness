// Exact finite checks for the two-thirds roommates reduction.
// C++17, no dependencies. Vertices use absolute indices in 64-bit sets.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <cstdlib>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Set = uint64_t;
using Clause = array<int,3>;
using Formula = vector<Clause>;
constexpr int cap=63;
using Row = array<int,cap>;
Set bit(int x) { return Set(1)<<x; }
int pop(Set x) { return __builtin_popcountll(x); }
int first(Set x) { return __builtin_ctzll(x); }
#define EACH(i,S) for(Set i##_left=(S); i##_left; i##_left&=i##_left-1) \
                  if(int i=first(i##_left); true)
void check(bool b) { if(!b) throw runtime_error("check failed"); }
int nextIn(int i,int offset=1) { return i-i%3+(i+offset)%3; }


// P, Q, three F's | R, variables, private supplies, clauses
struct Instance {
    Formula phi;
    int m,v,D,C,n;
    Set all,A,B,ports;
    array<Row,cap> rank{};
    Instance(int v, Formula f, bool reverseTail=false):phi(f),m(f.size()),v(v),
        D(18+3*v),C(D+3*m),n(C+3*m) {
        check(n<=cap && m>0 && v>0);
        all=bit(n)-1; A=bit(15)-1; B=all^A; ports=bit(C)-bit(D);
        for(int i=0;i<n;++i) {
            Row &r=rank[i];
            r.fill(n);
            int count=0;
            auto put=[&](int j){ check(j>=0 && j<n && i!=j && r[j]==n); r[j]=count++; };
            auto block=[&](int h){ for(int j=h;j<h+3;++j) put(j); };
            put(nextIn(i));
            if(i>=6 && i<15) {
                if(i%3==0) { put(6+(i-3)%9); put(6+i%9); }
                block(0); block(3);
                for(int j=D;j<C;++j) put(j);
                put(15);
            }
            if(i>=C) {
                int k=(i-C)/3, l=phi[k][i%3];
                check(l && abs(l)<=v);
                int h=15+3*abs(l);
                if(i%3!=2) block(D+3*k);
                if(l>0) { put(h+1); put(h); } else put(h+2);
                if(i%3==2) block(D+3*k);
            }
            put(nextIn(i,2));
            if(i>=18 && i<D) block(15);
            // Unspecified partners from the opposite block first.
            for(Set group:{i<15?B:A,i<15?A:B})
                for(int k=0;k<n;++k) {
                    int j=reverseTail?n-1-k:k;
                    if((group&bit(j)) && j!=i && r[j]==n) put(j);
                }
            check(count==n-1 && r[nextIn(i)]==0 && r[i]==n);
        }
    }

    // Candidates for an upper bound only. A literal need not be true.
    Row candidate(int mask,int choices) const {
        Row current;
        current.fill(n);
        auto edge=[&](int i,int j){
            check(current[i]==n && current[j]==n && i!=j);
            current[i]=rank[i][j]; current[j]=rank[j][i];
        };
        for(int j=0;j<3;++j) {
            int h=6+3*j, k=j==2?15:3*j;
            edge(h,h+1); edge(h+2,k); edge(k+1,k+2);
        }
        for(int i=0;i<v;++i) {
            int h=18+3*i+((mask>>i&1)?2:0);
            edge(h,nextIn(h));
        }
        for(int i=0;i<m;++i,choices/=3) {
            int h=C+3*i+choices%3, k=D+3*i;
            edge(h,nextIn(h,2)); edge(nextIn(h),k); edge(k+1,k+2);
        }
        return current;
    }
};

// Decide if a disjoint family of edges can reach a given score. A bit
// i -> j means that i would gain from j. The pivot is either omitted
// or matched on a positive edge. Stop when the target is met.
struct Challenge {
    array<Set,cap> out{},adj{};
    Challenge(const Instance &I, const Row &cur, Set voters, Set vertices) {
        EACH(i,voters) EACH(j,vertices)
            if(I.rank[i][j]<cur[i]) {
                out[i]|=bit(j); adj[i]|=bit(j); adj[j]|=bit(i);
            }
    }
    bool reaches(Set left,int need) const {
        if(need<=0) return true;
        if(pop(left)<need) return false;
        int pivot=-1,deg=cap+1,possible=0;
        EACH(i,left) {
            if(!(out[i]&left)) continue;
            ++possible;
            int d=pop(adj[i]&left);
            if(d<deg) { pivot=i; deg=d; }
        }
        if(possible<need) return false;
        Set rest=left^bit(pivot), options=adj[pivot]&rest;
        // Try edges giving two votes first.
        for(int score=2;score;--score) EACH(j,options) {
            int value=bool(out[pivot]&bit(j))+bool(out[j]&bit(pivot));
            if(value==score && reaches(rest^bit(j),need-value)) return true;
        }
        return possible>need && reaches(rest,need);
    }
    int maximum(Set vertices) const {
        int k=pop(vertices);
        while(!reaches(vertices,k)) --k;
        return k;
    }
};

// Exhaust all projections of the starting matching onto one block.
// Each external partner is optimistically replaced by the best outsider,
// even if used repeatedly. For unfinished vertices use the better of that
// and their best remaining partner. Both relaxations can only hurt N.
struct Search {
    const Instance &I;
    Set side,guest=0;
    Row outside{},cur{};
    long long nodes=0;
    int target,base,extra;
    Search(const Instance &I, Set side):I(I),side(side) {
        outside.fill(I.n);
        EACH(i,side) EACH(j,I.all^side)
            outside[i]=min(outside[i],I.rank[i][j]);
        cur=outside;
    }
    bool enough() {
        Challenge alt(I,cur,side,side|guest);
        if(alt.reaches(side|guest,target-base)) return true;
        if(extra>base) EACH(d,I.ports)
            if(alt.reaches(side^bit(d),target-extra)) return true;
        return false;
    }
    bool visit(Set left) {
        ++nodes;
        int pivot=-1,degree=cap+1;
        Set options=0;
        EACH(i,left) {
            cur[i]=outside[i];
            Set pairs=0;
            EACH(j,left) {
                cur[i]=min(cur[i],I.rank[i][j]);
                if(I.rank[i][j]<outside[i] || I.rank[j][i]<outside[j])
                    pairs|=bit(j);
            }
            if(pop(pairs)<degree) {
                pivot=i; options=pairs; degree=pop(pairs);
            }
        }
        if(enough()) return true;
        if(!left) return false;
        Set rest=left^bit(pivot);
        EACH(j,options) {
            cur[pivot]=I.rank[pivot][j]; cur[j]=I.rank[j][pivot];
            if(!visit(rest^bit(j))) return false;
        }
        // Includes singles and edges no better than outside for both.
        cur[pivot]=outside[pivot];
        return visit(rest);
    }
    bool certify(int k,int ordinary=0,int withGuest=0,Set g=0) {
        target=k; base=ordinary; extra=withGuest; guest=g;
        return visit(side);
    }
};

void test(string name,int v,Formula phi,bool reverseTail=false) {
    Instance I(v,phi,reverseTail);
    int upper=I.n+1;
    Row seed{};
    int choices=1;
    for(int i=0;i<I.m;++i) choices*=3;
    for(int mask=0;mask<(1<<v);++mask) for(int r=0;r<choices;++r) {
        Row M=I.candidate(mask,r);
        Challenge alt(I,M,I.all,I.all);
        if(!alt.reaches(I.all,upper)) {
            upper=alt.maximum(I.all); seed=M;
        }
    }
    // In A we allow an extra vertex from D in N, scoring A only.
    // Pick one ranked last among all ports by every A voter if possible.
    Set guest=0;
    EACH(d,I.ports) {
        bool worst=true;
        EACH(i,I.A) EACH(e,I.ports) if(I.rank[i][d]<I.rank[i][e]) worst=false;
        if(worst) {guest=bit(d); break;}
    }
    Search a(I,I.A),b(I,I.B);
    auto bound=[&](Set g) {
        int score=Challenge(I,seed,I.A,I.A|g).maximum(I.A|g);
        while(!a.certify(score,0,0,g)) --score;
        return score;
    };
    int plain=bound(0),augmented=I.n;
    if(guest) augmented=bound(guest);
    else { EACH(d,I.ports) augmented=min(augmented,bound(bit(d))); }
    int lower=upper;
    while(!b.certify(lower,plain,augmented)) --lower;

    // Only now classify the formula and compare with the proposed gap.
    bool sat=false;
    for(int mask=0;mask<(1<<v);++mask) {
        bool ok=true;
        for(auto clause:phi) {
            bool good=false;
            for(int l:clause) good|=bool(mask>>(abs(l)-1)&1)==(l>0);
            ok&=good;
        }
        sat|=ok;
    }
    cout<<name<<"  n="<<I.n<<"  "<<(sat?"SAT":"UNSAT")
        <<"  A="<<plain<<"/"<<augmented<<"  bounds=["<<lower<<","<<upper
        <<"]  nodes="<<a.nodes<<"+"<<b.nodes<<endl;
    check(lower==upper && upper==2*(I.n/3)-int(sat));
}
// Direct enumeration, including every possible single, for small
// induced subinstances. Do not use the challenge recursion or its pruning.
vector<Row> enumerate(const Instance &I, Set S) {
    if(!S) {
        Row r;
        r.fill(I.n);
        return {r};
    }
    int i=first(S);
    S^=bit(i);
    vector<Row> result=enumerate(I,S);
    EACH(j,S) {
        for(auto r:enumerate(I,S^bit(j))) {
            r[i]=I.rank[i][j]; r[j]=I.rank[j][i];
            result.push_back(r);
        }
    }
    return result;
}
void crosscheck() {
    Instance I(1,{{1,-1,1}});
    int checked=0;
    for(Set S:{Set(7),Set(63)<<6,Set(511)<<18}) {
        auto rows=enumerate(I,S);
        for(const Row &M:rows) {
            int best=0;
            for(const Row &N:rows) {
                int gain=0;
                EACH(i,S) gain+=N[i]<M[i];
                best=max(gain,best);
            }
            check(Challenge(I,M,S,S).maximum(S)==best);
            ++checked;
        }
    }
    cout<<"Directly checked "<<checked<<" starting matchings."<<endl;
}
int main() {
    crosscheck();
    test("positive",1,{{1,1,1}});
    test("opposite",1,{{1,1,1},{-1,-1,-1}});
    test("same size",1,{{-1,-1,-1},{-1,1,1}});
    test("reverse",1,{{-1,-1,-1},{1,1,1}},true);
    test("distinct",3,{{-1,2,3}});
    cout<<"All checks passed.\n";
}
