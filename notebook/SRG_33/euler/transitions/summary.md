# Gaps at the first two events

Steps 3 through 1,000. The scan enumerated 2,522,441 unordered nonunit splits. G is the first shared height. E is the first Euler overcount. The last step has no successor in this scan.

Run **python -B scan.py** with Python 3.9 or newer. The script uses only the standard library. It enumerates all splits up to the predicted Euler product. It finds the first repeated product and the first product with two distinct unordered atom lists directly. It checks both products, all four sides at each event and the transition families against the formulas. The comparisons use integers and fractions, including sign checks before squaring radicals.

## Reading the table

For inner split c ≤ d the radius is R = (c+d)/2 and offset x = (d−c)/2. Offset is the horizontal distance to the centreline. Separation 2x is zero when only one inner mark exists. Gap is the outer radius minus R. Shortfall is R − √(cd). Relative and pane are x divided by R and by the outer radius, respectively. Height difference means √E − √G with E and G taken as products.

At K = 322 both events have gap 51842, offset 322, separation 644, shortfall 8.478172856 to nine places, relative 322/6119 and pane 322/57961. Their height difference is zero.

Baseline compares each quantity to its value at step 322. The other threshold is the number 322 itself. For a ratio the latter comparison is automatic. Counts are disjoint. Positive equality excludes zero. At baseline zero the zero column gives all equalities. In [the full scan](gaps.csv) the comparison labels are zero, lt, eq and gt, respectively. Fraction columns use p/q. Decimal columns are rounded for display.

| Quantity | Threshold | Zero | Positive below | Positive equal | Above | Total ≤ | Positive equality steps |
|---|---|---:|---:|---:|---:|---:|---|
| G_gap | baseline | 0 | 319 | 1 | 678 | 320 | 322 |
| G_gap | 322 | 0 | 23 | 0 | 975 | 23 | none |
| G_offset | baseline | 30 | 84 | 1 | 883 | 115 | 322 |
| G_offset | 322 | 30 | 84 | 1 | 883 | 115 | 322 |
| G_separation | baseline | 30 | 84 | 1 | 883 | 115 | 322 |
| G_separation | 322 | 30 | 51 | 0 | 917 | 81 | none |
| G_relative | baseline | 30 | 41 | 1 | 926 | 72 | 322 |
| G_relative | 322 | 30 | 968 | 0 | 0 | 998 | none |
| G_pane | baseline | 30 | 52 | 1 | 915 | 83 | 322 |
| G_pane | 322 | 30 | 968 | 0 | 0 | 998 | none |
| G_shortfall | baseline | 30 | 55 | 1 | 912 | 86 | 322 |
| G_shortfall | 322 | 30 | 278 | 0 | 690 | 308 | none |
| E_gap | baseline | 0 | 319 | 1 | 678 | 320 | 322 |
| E_gap | 322 | 0 | 23 | 0 | 975 | 23 | none |
| E_offset | baseline | 47 | 87 | 1 | 863 | 135 | 322 |
| E_offset | 322 | 47 | 87 | 1 | 863 | 135 | 322 |
| E_separation | baseline | 47 | 87 | 1 | 863 | 135 | 322 |
| E_separation | 322 | 47 | 52 | 0 | 899 | 99 | none |
| E_relative | baseline | 47 | 43 | 1 | 907 | 91 | 322 |
| E_relative | 322 | 47 | 951 | 0 | 0 | 998 | none |
| E_pane | baseline | 47 | 54 | 1 | 896 | 102 | 322 |
| E_pane | 322 | 47 | 951 | 0 | 0 | 998 | none |
| E_shortfall | baseline | 47 | 56 | 1 | 894 | 104 | 322 |
| E_shortfall | 322 | 47 | 302 | 0 | 649 | 349 | none |
| height_difference | baseline | 832 | 0 | 0 | 166 | 832 | none |
| height_difference | 322 | 832 | 27 | 0 | 139 | 859 | none |

## Steps followed by four marks becoming three

Each listed K has four ordered starts and K+1 has three. The two steps use their own first event.

**G** (29)  7, 14, 23, 34, 47, 62, 79, 98, 119, 142, 167, 194, 223, 254, 287, 322, 359, 398, 439, 482, 527, 574, 623, 674, 727, 782, 839, 898, 959

**E** (45)  5, 7, 11, 14, 23, 34, 39, 47, 59, 62, 79, 95, 98, 111, 119, 142, 167, 179, 194, 209, 223, 254, 287, 305, 311, 322, 335, 359, 398, 419, 439, 482, 527, 574, 599, 611, 623, 674, 727, 759, 782, 839, 898, 935, 959

**Only E**  5, 11, 39, 59, 95, 111, 179, 209, 305, 311, 335, 419, 599, 611, 759, 935

## Positive distances no larger than their values at step 322

**G_gap**  3–322

**G_offset**  4–7, 9–14, 16–23, 25–27, 29, 31–34, 37–39, 41, 43–44, 47, 49, 51, 53–55, 59, 62, 64–65, 69, 71, 76–77, 79, 83, 87, 89–90, 95, 98, 103, 107, 109, 116, 119, 125, 129, 131, 139, 142, 153, 155, 167, 179, 181, 194, 207, 209, 223, 239, 254, 271, 287, 305, 322, 341, 379, 419, 461, 505, 551, 599

**G_separation**  4–7, 9–14, 16–23, 25–27, 29, 31–34, 37–39, 41, 43–44, 47, 49, 51, 53–55, 59, 62, 64–65, 69, 71, 76–77, 79, 83, 87, 89–90, 95, 98, 103, 107, 109, 116, 119, 125, 129, 131, 139, 142, 153, 155, 167, 179, 181, 194, 207, 209, 223, 239, 254, 271, 287, 305, 322, 341, 379, 419, 461, 505, 551, 599

**G_relative**  71, 89, 109, 131, 155, 181, 209, 239, 271, 305, 322, 341, 359, 379, 398, 419, 439, 461, 482, 505, 527, 551, 574, 599, 623, 649, 674, 701, 727, 755, 782, 809, 811, 839, 867, 869, 898, 927, 929, 959, 989, 991

**G_pane**  155, 181, 209, 239, 271, 305, 322, 341, 359, 379, 398, 419, 439, 461, 482, 503, 505, 527, 549, 551, 574, 597, 599, 623, 647, 649, 671, 674, 699, 701, 724, 727, 753, 755, 779, 782, 809, 811, 836, 839, 863, 867, 869, 895, 898, 923, 927, 929, 956, 959, 985, 989, 991

**G_shortfall**  4–7, 9, 11, 13–14, 17, 19–20, 23, 27, 29, 34, 39, 41, 47, 53, 55, 62, 69, 71, 79, 89, 98, 109, 119, 131, 142, 155, 167, 181, 194, 209, 223, 239, 254, 271, 287, 305, 322, 341, 379, 419, 461, 505, 551, 599, 649, 701, 755, 811, 869, 929, 991

**E_gap**  Add none to the corresponding G list and remove none.

**E_offset**  Add 28, 30, 42, 52, 58, 82 to the corresponding G list and remove 4, 6, 12.

**E_separation**  Add 28, 30, 42, 52, 58, 82 to the corresponding G list and remove 4, 6, 12.

**E_relative**  Add 682, 838 to the corresponding G list and remove none.

**E_pane**  Add 682, 838 to the corresponding G list and remove none.

**E_shortfall**  Add 10, 18, 22 to the corresponding G list and remove 4, 6.
