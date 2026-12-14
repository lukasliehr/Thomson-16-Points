// Verify a graph-specific energy bound from integer harmonic squares.
// Tables for the chord polynomials are computed over Q in certify.py.
#include <cstdint>
#include <cstring>
#include <limits>
#include <algorithm>
using std::int64_t;
using wide = __int128;
constexpr int64_t scale = int64_t(1) << 30;
static constexpr int64_t bad = std::numeric_limits<int64_t>::min();

extern "C" int64_t check_bound(int d, int rows, int types,
    const int64_t* table, const unsigned char* slots,
    const unsigned char* ranks, const char* packed, const unsigned char* cuts) {
    if (d < 1 || d > 12 || rows <= 0 || types <= 0) return bad;
    int64_t gram[12][16][16] = {};
    for (int l=0; l<d; ++l) {
        if (ranks[l]>16) return bad;
        for (int k=0; k<ranks[l]; ++k, packed+=32) {
            std::int16_t factors[16];
            std::memcpy(factors,packed,32);
            for (int i=0; i<16; ++i)
                for (int j=i; j<16; ++j)
                    gram[l][i][j] += int64_t(factors[i])*factors[j];
        }
    }
    wide sum=0;
    for (int i=0; i<16; ++i) {
        for (int l=0; l<d; ++l) sum-=wide(gram[l][i][i])*(1<<26);
        for (int j=i+1; j<16; ++j) {
            unsigned box=*slots++;
            if (box>=unsigned(types)) return bad;
            const int64_t* p=table + int64_t(box)*rows*(d+1);
            int first=0, stop=rows;
            if (cuts) {
                first=(*cuts++)*(2*d+2);
                stop=(*cuts++)*(2*d+2);
                if (first>=stop || stop>rows) return bad;
                p+=first*(d+1);
            }
            // The input table is bounded in absolute value by 2^28.
            // With the following test every sum in the loop fits int64.
            int64_t coeff[12], size=scale, loss=0;
            for (int l=0; l<d; ++l) {
                int64_t z=gram[l][i][j];
                coeff[l]=z;
                size+=z<0 ? -z:z;
                loss+=std::min(int64_t(0),z);
            }
            if (size>=(int64_t(1)<<34)) return bad;
            int64_t minimum=std::numeric_limits<int64_t>::max();
            for (int r=first; r<stop; ++r) {
                int64_t value=scale * (*p++);
                for (int l=0; l<d; ++l) value+=coeff[l]*(*p++);
                minimum=std::min(minimum,value);
            }
            sum+=wide(minimum)+loss;
        }
    }
    // Return the lower bound rounded down, in units of 2^-42.
    if (sum<=0 || sum>=(wide(1)<<76)) return bad;
    return int64_t(sum/(1<<14));
}
