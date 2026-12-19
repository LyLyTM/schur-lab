# schur-lab

Mô phỏng chính xác (exact, không lấy mẫu) của bài báo **"Exact values and
extremal colorings for the three-color off-diagonal generalized Schur
numbers S(3; 2, 2, k)"** (Tanbir Ahmed, Luis Boza, M. Pastora Revuelta,
arXiv:2612.27463, nộp 16/12/2026): https://arxiv.org/abs/2612.27463

## Bài toán

Tô `[N] = {1, ..., N}` bằng đỏ/xanh dương/xanh lá (R/B/G). Tô màu *hợp lệ*
nếu R và B không chứa nghiệm `x + y = z` (được lặp phần tử) và G không
chứa nghiệm `x_1 + ... + x_k = t` (được lặp). `S(3; 2, 2, k)` là `N` nhỏ
nhất mà mọi cách tô đều có nghiệm đơn sắc; tô màu hợp lệ trên `[S-1]` gọi
là *cực trị* (extremal). Bài báo chứng minh, với `u = k-1`:

```
S(3; 2, 2, k) = 9k-4  nếu k không đồng dư 1 (mod 5),  9k-5  nếu ngược lại
E(k) = 2*3^u                       (k>=3, 5 không chia hết u)
     = 8*3^(u-1)                   (10 chia hết u)
     = 8*3^(u-1) + (u+3-2d)2^u + 2^d(2^(d+1)-1),  d = floor((u+3)/8)
                                     (u đồng dư 5 mod 10, họ modulo 4)
```

và phân loại mọi tô màu cực trị: trường hợp thường chỉ một cấp số cộng
`F = {2u+5i : 1<=i<=u}` được tô tùy ý (còn lại cố định, sai khác hoán đổi
R/B); trường hợp `5 | u` có họ loại 5 (phần tử xanh lá nhỏ nhất 5) và, đúng
khi `k = 5m+1` với `m` lẻ, họ loại 4 (phần tử xanh lá nhỏ nhất 4, bị ràng
buộc bởi ba điều kiện tập con (7)(8)(9)). Đáng chú ý: chỉ cần cấm trong G
hai phương trình rút gọn `x + jy + (k-1-j)z = t` với `j in {1, 3}` là giữ
nguyên cả ngưỡng lẫn tập cực trị (Theorem 1.3), nhưng một test đơn
`(k-2,1,1)` thì không đủ khi `k mod 11 in {6,7,8,9}` (Theorem 1.4).

Repo này cài: bộ đếm chính xác bằng backtracking MRV + lan truyền đơn vị
(unit propagation) trên mặt nạ bit (đếm được cả tô màu hợp lệ lẫn
"admissible" theo hai test rút gọn, và theo từng test phân hoạch tùy ý);
cả ba họ cấu trúc cực trị sinh tường minh; xây dựng modulo 5 của mục 2 với
điều kiện iff của Proposition 2.1; các chứng nhân Lemma 7.1 (Bảng 16/14),
Lemma 7.2 (modulo 11) và Appendix A; đếm clause của mã hóa admissible ở
mục 3. Chỉ dùng thư viện chuẩn Python.

## Chạy

```bash
python3 -m unittest discover -s tests -v            # 28 test, ~12 giây
PYTHONPATH=. python3 benchmarks/bench_schur.py      # 15 bảng, ~100 giây
```

## Phát hiện chính (đo được)

- **Liệt kê độc lập khớp tuyệt đối phân loại.** Bộ đếm MRV + propagation
  (không dùng cấu trúc bài báo) đếm tô màu hợp lệ trên `[S-1]` cho
  k=2..7 được đúng 18, 18, 54, 162, **846**, 1458 = E(k); trên `[S]` được
  0 (k<=6). Đếm theo hai test rút gọn `j in {1,3}` cho cùng các số đó —
  Theorem 1.3 tái lập bằng liệt kê, không phải bằng chứng chỉ. Họ cực trị
  sinh từ phân loại cũng khớp từng phần tử với tập liệt kê ở k=4 và hợp
  lệ toàn bộ ở k<=8 (4.374 tô màu).
- **MRV + propagation là thứ làm liệt kê khả thi.** DFS tuần tự theo thứ
  tự 1..N cần 9.552.447 nút ở k=5; MRV + lan truyền đơn vị cần 1.152 nút
  (ít hơn ~8.300 lần), và k=7 chỉ 18.504 nút. Nhánh `1 = G` chết sau
  <=123 nút mọi k<=7: phần tử 1 không bao giờ xanh lá ở cực trị (k>=3).
  Điểm mấu chốt là DP xanh lá phải cho phép *tái dùng* phần tử (nghiệm
  `4+4+4=12`): DP cập nhật giảm dần kiểu tập con đếm thừa 115.684 tô màu
  "hợp lệ" giả ở k=3 thay vì 18.
- **Một test không đủ, và khoảng cách phình nhanh.** Số tô màu qua test
  đơn `(k-2,1,1)` trên `[S-1]` là 18/54/162 (= E(k), k<=5) nhưng
  1.250 ở k=6 (1,48x E) và 11.640 ở k=7 (7,98x E); cặp hai test rút gọn
  quay về đúng E(k). Mọi phân hoạch <=3 phần không có hai phần 1 đều bị
  chứng nhân Lemma 7.1 giết (qua test nhưng có nghiệm xanh lá đầy đủ),
  kiểm chứng trực tiếp k=3..9.
- **Chứng nhân tái lập từng con số.** Tám từ Bảng 16 cho đúng Bảng 17
  (số nghiệm xanh lá 2,1,3,15,4,11,1,11; tổng nhỏ nhất 10..67; 0 ngoại
  lệ). Xây dựng Bảng 14 đúng cho mọi k=10..40 (kiểm bằng DP cặp/ba của
  chính bài báo), chứng nhân modulo 11 qua test `(k-2,1,1)` tới tận độ
  dài `11k-15` cho k mod 11 in {6,7,8,9}, và xây dựng Appendix A dài
  `28*floor((k-1)/3)-5` vẫn không có nghiệm xanh lá ít singleton ngay cả
  khi dài hơn cả S (k=40: 359 > 356).
- **Cứng nhắc (rigidity) đo được bằng lật một vị trí.** Ở họ thường, lật
  bất kỳ vị trí nào ngoài cấp số tự do F đều phá tính hợp lệ (104/104
  lần lật ở k=7, 120/120 ở k=8), lật trong F luôn giữ hợp lệ. Ở k=6, đồ
  thị Hamming của 846 cực trị có đúng 4 thành phần 324+324+99+99
  (loại 5 / loại 4 x hai hướng), khoảng cách BFS bằng khoảng cách
  Hamming trên 15.615/15.615 cặp kiểm tra; đỉnh loại 5 đều bậc 10, đỉnh
  loại 4 bậc <=8 và có đỉnh bậc 1.
- **Điều kiện loại 4 là iff thật.** Liệt kê toàn bộ 4.096 tô màu trong
  miền loại 4 ở k=6: đúng 99 hợp lệ mỗi hướng, và ba điều kiện (7)(8)(9)
  khớp tính hợp lệ trên 4.096/4.096. Đếm theo tập con I cho k=16 được
  229.390/hướng, khớp công thức đóng.
- **Một bước dưới cực trị đã phình.** Số tô màu hợp lệ trên `[S-2]` là
  114/42/174/162/3.112/3.402 (k=2..7): chỉ 16-43% trong số đó mở rộng
  được thành cực trị, trừ k=5 nơi mọi tô màu hợp lệ trên `[S-2]` đều mở
  rộng duy nhất (162 = E(5)). Phân loại ở `[S-2]` (câu hỏi mở của bài
  báo) vì thế lớn hơn hẳn ở `[S-1]`.
- **Mã hóa clause khớp Bảng 4 từng số.** Đếm support phân biệt (Schur cho
  R/B, support rút gọn cho G) cộng clause đỉnh/loại trừ từng cặp/2 clause
  mẫu cho đúng số clause ban đầu của bài báo ở cả 7 trường hợp
  u=2,3,4,6,7,8,9 (646 ... 13.903), xác nhận cách dựng clause ở mục 3
  được hiểu đúng.
- **Xây dựng modulo 5 tối ưu duy nhất.** Quét lưới toàn bộ
  `(alpha, beta, gamma)` hợp lệ theo điều kiện đồng dư cho k=3..12: bộ ba
  tối đa hóa gamma là duy nhất và đúng công thức Proposition 2.2; điều
  kiện iff của Proposition 2.1 khớp tính hợp lệ trên mọi bộ ba ngẫu nhiên
  kiểm tra. Phản xạ `n -> N_k+1-n`: số cực trị bất biến liệt kê được khớp
  công thức (k=6: 26 = 18 loại 5 + 8 loại 4); phần tử xanh lá nhỏ nhất
  chia 846 cực trị k=6 thành 648 (bằng 5) + 198 (bằng 4) như bài báo.

## English summary

Exact toy simulation of Ahmed–Boza–Revuelta (arXiv:2612.27463) on
S(3; 2, 2, k): an MRV + unit-propagation bit-mask enumerator independently
reproduces the extremal counts E(k) for k <= 7 (846 at k=6) for both the
full green equation and the two restricted tests j in {1, 3}, and finds
none at N = S (k <= 6). All three extremal families are generated
explicitly and verified; the type-4 conditions (7)(8)(9) are iff on all
4096 domain colourings at k=6. Single-test (k-2,1,1) passing counts grow
from E(k) (k <= 5) to 1250 (k=6) and 11640 (k=7). Lemma 7.1/7.2 and
Appendix A witnesses reproduce Tables 16-17 exactly, and the admissible
clause encoding reproduces Table 4 initial clause counts digit for digit.
Standard library only; 28 tests, 15 benchmark tables.
