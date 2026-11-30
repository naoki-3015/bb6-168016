Require Import List Arith Lia.
Require Import Grind40h.

(* Factored list identities for the PX2A steps of           *)
(* CASCADE72 whose produced (1, 2)s merge into a spine      *)
(* repeat of length > 175000 (auto-detected by gen72.py).   *)
Lemma E72ssaX : 448515424900 = 1048576 * 427737 + 672388.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssaX : 672388 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssaX : 448515424900 / 1048576 = 427737.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssaX E72ssaX). Qed.
Lemma M72ssaX : 448515424900 mod 1048576 = 672388.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssaX E72ssaX). Qed.
Lemma E72ssaY : 448515424898 = 1048576 * 427737 + 672386.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssaY : 672386 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssaY : 448515424898 / 1048576 = 427737.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssaY E72ssaY). Qed.
Lemma M72ssaY : 448515424898 mod 1048576 = 672386.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssaY E72ssaY). Qed.
Lemma E72ssa : 672386 + 2 = 672388.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM72ssa : 448515424900 = S (S 448515424898).
Proof.
  rewrite <- (ADD2S 448515424898).
  rewrite (Nat.div_mod_eq 448515424900 1048576) at 1.
  rewrite D72ssaX, M72ssaX.
  rewrite (Nat.div_mod_eq 448515424898 1048576).
  rewrite D72ssaY, M72ssaY.
  rewrite <- Nat.add_assoc.
  rewrite (E72ssa).
  reflexivity.
Qed.
Lemma REP72a : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 448515424898 ++ w
  = (1, 1) :: repeat (1, 2) 448515424900 ++ w.
Proof. intro w. rewrite NUM72ssa. reflexivity. Qed.
Lemma NUM72ta1 : 321765375861 = S (S (S 321765375858)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ta2 : 52464894125 = S 52464894124.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ta3 : 321765375859 = S 321765375858.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E72ssbX : 52464894125 = 1048576 * 50034 + 442541.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssbX : 442541 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssbX : 52464894125 / 1048576 = 50034.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssbX E72ssbX). Qed.
Lemma M72ssbX : 52464894125 mod 1048576 = 442541.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssbX E72ssbX). Qed.
Lemma E72ssbY : 52464894123 = 1048576 * 50034 + 442539.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssbY : 442539 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssbY : 52464894123 / 1048576 = 50034.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssbY E72ssbY). Qed.
Lemma M72ssbY : 52464894123 mod 1048576 = 442539.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssbY E72ssbY). Qed.
Lemma E72ssb : 442539 + 2 = 442541.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM72ssb : 52464894125 = S (S 52464894123).
Proof.
  rewrite <- (ADD2S 52464894123).
  rewrite (Nat.div_mod_eq 52464894125 1048576) at 1.
  rewrite D72ssbX, M72ssbX.
  rewrite (Nat.div_mod_eq 52464894123 1048576).
  rewrite D72ssbY, M72ssbY.
  rewrite <- Nat.add_assoc.
  rewrite (E72ssb).
  reflexivity.
Qed.
Lemma REP72b : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 52464894123 ++ w
  = (1, 1) :: repeat (1, 2) 52464894125 ++ w.
Proof. intro w. rewrite NUM72ssb. reflexivity. Qed.
Lemma NUM72tb1 : 26923062600 = S (S (S 26923062597)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tb2 : 2589186773 = S 2589186772.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tb3 : 26923062598 = S 26923062597.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E72sscX : 2589186773 = 1048576 * 2469 + 252629.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72sscX : 252629 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72sscX : 2589186773 / 1048576 = 2469.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72sscX E72sscX). Qed.
Lemma M72sscX : 2589186773 mod 1048576 = 252629.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72sscX E72sscX). Qed.
Lemma E72sscY : 2589186771 = 1048576 * 2469 + 252627.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72sscY : 252627 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72sscY : 2589186771 / 1048576 = 2469.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72sscY E72sscY). Qed.
Lemma M72sscY : 2589186771 mod 1048576 = 252627.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72sscY E72sscY). Qed.
Lemma E72ssc : 252627 + 2 = 252629.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM72ssc : 2589186773 = S (S 2589186771).
Proof.
  rewrite <- (ADD2S 2589186771).
  rewrite (Nat.div_mod_eq 2589186773 1048576) at 1.
  rewrite D72sscX, M72sscX.
  rewrite (Nat.div_mod_eq 2589186771 1048576).
  rewrite D72sscY, M72sscY.
  rewrite <- Nat.add_assoc.
  rewrite (E72ssc).
  reflexivity.
Qed.
Lemma REP72c : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2589186771 ++ w
  = (1, 1) :: repeat (1, 2) 2589186773 ++ w.
Proof. intro w. rewrite NUM72ssc. reflexivity. Qed.
Lemma NUM72tc1 : 1601251241 = S (S (S 1601251238)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tc2 : 221248228 = S 221248227.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tc3 : 1601251239 = S 1601251238.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E72ssdX : 221248228 = 1048576 * 210 + 1047268.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssdX : 1047268 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssdX : 221248228 / 1048576 = 210.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssdX E72ssdX). Qed.
Lemma M72ssdX : 221248228 mod 1048576 = 1047268.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssdX E72ssdX). Qed.
Lemma E72ssdY : 221248226 = 1048576 * 210 + 1047266.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssdY : 1047266 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssdY : 221248226 / 1048576 = 210.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssdY E72ssdY). Qed.
Lemma M72ssdY : 221248226 mod 1048576 = 1047266.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssdY E72ssdY). Qed.
Lemma E72ssd : 1047266 + 2 = 1047268.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM72ssd : 221248228 = S (S 221248226).
Proof.
  rewrite <- (ADD2S 221248226).
  rewrite (Nat.div_mod_eq 221248228 1048576) at 1.
  rewrite D72ssdX, M72ssdX.
  rewrite (Nat.div_mod_eq 221248226 1048576).
  rewrite D72ssdY, M72ssdY.
  rewrite <- Nat.add_assoc.
  rewrite (E72ssd).
  reflexivity.
Qed.
Lemma REP72d : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 221248226 ++ w
  = (1, 1) :: repeat (1, 2) 221248228 ++ w.
Proof. intro w. rewrite NUM72ssd. reflexivity. Qed.
Lemma NUM72td1 : 27158224 = S (S (S 27158221)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72td2 : 1360629 = S 1360628.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72td3 : 27158222 = S 27158221.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72sse : 1360629 = S (S 1360627).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72e : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1360627 ++ w
  = (1, 1) :: repeat (1, 2) 1360629 ++ w.
Proof. intro w. rewrite NUM72sse. reflexivity. Qed.
Lemma NUM72te1 : 831320 = S (S (S 831317)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72te2 : 150379 = S 150378.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72te3 : 831318 = S 831317.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssf : 2721262 = S (S 2721260).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72f : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2721260 ++ w
  = (1, 1) :: repeat (1, 2) 2721262 ++ w.
Proof. intro w. rewrite NUM72ssf. reflexivity. Qed.
Lemma NUM72tf1 : 1891188 = S (S (S 1891185)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tf2 : 300761 = S 300760.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tf3 : 1891186 = S 1891185.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssg : 300761 = S (S 300759).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72g : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 300759 ++ w
  = (1, 1) :: repeat (1, 2) 300761 ++ w.
Proof. intro w. rewrite NUM72ssg. reflexivity. Qed.
Lemma NUM72tg1 : 177530 = S (S (S 177527)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tg2 : 42771 = S 42770.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tg3 : 177528 = S 177527.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssh : 601526 = S (S 601524).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72h : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 601524 ++ w
  = (1, 1) :: repeat (1, 2) 601526 ++ w.
Proof. intro w. rewrite NUM72ssh. reflexivity. Qed.
Lemma NUM72th1 : 392746 = S (S (S 392743)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72th2 : 101623 = S 101622.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72th3 : 392744 = S 392743.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssi : 5442528 = S (S 5442526).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72i : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 5442526 ++ w
  = (1, 1) :: repeat (1, 2) 5442528 ++ w.
Proof. intro w. rewrite NUM72ssi. reflexivity. Qed.
Lemma NUM72ti1 : 2807871 = S (S (S 2807868)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ti2 : 1203055 = S 1203054.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ti3 : 2807869 = S 2807868.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssj : 1203055 = S (S 1203053).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72j : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1203053 ++ w
  = (1, 1) :: repeat (1, 2) 1203055 ++ w.
Proof. intro w. rewrite NUM72ssj. reflexivity. Qed.
Lemma NUM72tj1 : 791023 = S (S (S 791020)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tj2 : 213797 = S 213796.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tj3 : 791021 = S 791020.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssk : 213797 = S (S 213795).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72k : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 213795 ++ w
  = (1, 1) :: repeat (1, 2) 213797 ++ w.
Proof. intro w. rewrite NUM72ssk. reflexivity. Qed.
Lemma NUM72tk1 : 130123 = S (S (S 130120)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tk2 : 15145 = S 15144.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tk3 : 130121 = S 130120.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E72sslX : 442496460 = 1048576 * 421 + 1045964.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72sslX : 1045964 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72sslX : 442496460 / 1048576 = 421.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72sslX E72sslX). Qed.
Lemma M72sslX : 442496460 mod 1048576 = 1045964.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72sslX E72sslX). Qed.
Lemma E72sslY : 442496458 = 1048576 * 421 + 1045962.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72sslY : 1045962 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72sslY : 442496458 / 1048576 = 421.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72sslY E72sslY). Qed.
Lemma M72sslY : 442496458 mod 1048576 = 1045962.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72sslY E72sslY). Qed.
Lemma E72ssl : 1045962 + 2 = 1045964.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM72ssl : 442496460 = S (S 442496458).
Proof.
  rewrite <- (ADD2S 442496458).
  rewrite (Nat.div_mod_eq 442496460 1048576) at 1.
  rewrite D72sslX, M72sslX.
  rewrite (Nat.div_mod_eq 442496458 1048576).
  rewrite D72sslY, M72sslY.
  rewrite <- Nat.add_assoc.
  rewrite (E72ssl).
  reflexivity.
Qed.
Lemma REP72l : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 442496458 ++ w
  = (1, 1) :: repeat (1, 2) 442496460 ++ w.
Proof. intro w. rewrite NUM72ssl. reflexivity. Qed.
Lemma NUM72tl1 : 229357607 = S (S (S 229357604)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tl2 : 11286817 = S 11286816.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tl3 : 229357605 = S 229357604.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssm : 11286817 = S (S 11286815).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72m : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 11286815 ++ w
  = (1, 1) :: repeat (1, 2) 11286817 ++ w.
Proof. intro w. rewrite NUM72ssm. reflexivity. Qed.
Lemma NUM72tm1 : 8212068 = S (S (S 8212065)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tm2 : 1662473 = S 1662472.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tm3 : 8212066 = S 8212065.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssn : 1662473 = S (S 1662471).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72n : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1662471 ++ w
  = (1, 1) :: repeat (1, 2) 1662473 ++ w.
Proof. intro w. rewrite NUM72ssn. reflexivity. Qed.
Lemma NUM72tn1 : 288671 = S (S (S 288668)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tn2 : 40016 = S 40015.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tn3 : 288669 = S 288668.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72sso : 22573638 = S (S 22573636).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72o : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 22573636 ++ w
  = (1, 1) :: repeat (1, 2) 22573638 ++ w.
Proof. intro w. rewrite NUM72sso. reflexivity. Qed.
Lemma NUM72to1 : 16173936 = S (S (S 16173933)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72to2 : 3370699 = S 3370698.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72to3 : 16173934 = S 16173933.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssp : 3370699 = S (S 3370697).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72p : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3370697 ++ w
  = (1, 1) :: repeat (1, 2) 3370699 ++ w.
Proof. intro w. rewrite NUM72ssp. reflexivity. Qed.
Lemma NUM72tp1 : 1825361 = S (S (S 1825358)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tp2 : 81889 = S 81888.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tp3 : 1825359 = S 1825358.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssq : 190818 = S (S 190816).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72q : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 190816 ++ w
  = (1, 1) :: repeat (1, 2) 190818 ++ w.
Proof. intro w. rewrite NUM72ssq. reflexivity. Qed.
Lemma NUM72tq1 : 95775 = S (S (S 95772)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tq2 : 1374 = S 1373.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tq3 : 95773 = S 95772.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssr : 426742 = S (S 426740).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72r : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 426740 ++ w
  = (1, 1) :: repeat (1, 2) 426742 ++ w.
Proof. intro w. rewrite NUM72ssr. reflexivity. Qed.
Lemma NUM72tr1 : 219374 = S (S (S 219371)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tr2 : 14617 = S 14616.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tr3 : 219372 = S 219371.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E72sssX : 45147280 = 1048576 * 43 + 58512.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72sssX : 58512 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72sssX : 45147280 / 1048576 = 43.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72sssX E72sssX). Qed.
Lemma M72sssX : 45147280 mod 1048576 = 58512.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72sssX E72sssX). Qed.
Lemma E72sssY : 45147278 = 1048576 * 43 + 58510.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72sssY : 58510 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72sssY : 45147278 / 1048576 = 43.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72sssY E72sssY). Qed.
Lemma M72sssY : 45147278 mod 1048576 = 58510.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72sssY E72sssY). Qed.
Lemma E72sss : 58510 + 2 = 58512.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM72sss : 45147280 = S (S 45147278).
Proof.
  rewrite <- (ADD2S 45147278).
  rewrite (Nat.div_mod_eq 45147280 1048576) at 1.
  rewrite D72sssX, M72sssX.
  rewrite (Nat.div_mod_eq 45147278 1048576).
  rewrite D72sssY, M72sssY.
  rewrite <- Nat.add_assoc.
  rewrite (E72sss).
  reflexivity.
Qed.
Lemma REP72s : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 45147278 ++ w
  = (1, 1) :: repeat (1, 2) 45147280 ++ w.
Proof. intro w. rewrite NUM72sss. reflexivity. Qed.
Lemma NUM72ts1 : 32006173 = S (S (S 32006170)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ts2 : 7167857 = S 7167856.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ts3 : 32006171 = S 32006170.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72sst : 7167857 = S (S 7167855).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72t : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 7167855 ++ w
  = (1, 1) :: repeat (1, 2) 7167857 ++ w.
Proof. intro w. rewrite NUM72sst. reflexivity. Qed.
Lemma NUM72tt1 : 4224187 = S (S (S 4224184)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tt2 : 546217 = S 546216.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tt3 : 4224185 = S 4224184.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssu : 546217 = S (S 546215).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72u : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 546215 ++ w
  = (1, 1) :: repeat (1, 2) 546217 ++ w.
Proof. intro w. rewrite NUM72ssu. reflexivity. Qed.
Lemma NUM72tu1 : 79061 = S (S (S 79058)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tu2 : 40908 = S 40907.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tu3 : 79059 = S 79058.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssv : 1171498 = S (S 1171496).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72v : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1171496 ++ w
  = (1, 1) :: repeat (1, 2) 1171498 ++ w.
Proof. intro w. rewrite NUM72ssv. reflexivity. Qed.
Lemma NUM72tv1 : 587125 = S (S (S 587122)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tv2 : 3530 = S 3529.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tv3 : 587123 = S 587122.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E72sswX : 5452135410 = 1048576 * 5199 + 588786.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72sswX : 588786 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72sswX : 5452135410 / 1048576 = 5199.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72sswX E72sswX). Qed.
Lemma M72sswX : 5452135410 mod 1048576 = 588786.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72sswX E72sswX). Qed.
Lemma E72sswY : 5452135408 = 1048576 * 5199 + 588784.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72sswY : 588784 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72sswY : 5452135408 / 1048576 = 5199.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72sswY E72sswY). Qed.
Lemma M72sswY : 5452135408 mod 1048576 = 588784.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72sswY E72sswY). Qed.
Lemma E72ssw : 588784 + 2 = 588786.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM72ssw : 5452135410 = S (S 5452135408).
Proof.
  rewrite <- (ADD2S 5452135408).
  rewrite (Nat.div_mod_eq 5452135410 1048576) at 1.
  rewrite D72sswX, M72sswX.
  rewrite (Nat.div_mod_eq 5452135408 1048576).
  rewrite D72sswY, M72sswY.
  rewrite <- Nat.add_assoc.
  rewrite (E72ssw).
  reflexivity.
Qed.
Lemma REP72w : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 5452135408 ++ w
  = (1, 1) :: repeat (1, 2) 5452135410 ++ w.
Proof. intro w. rewrite NUM72ssw. reflexivity. Qed.
Lemma NUM72tw1 : 3545521827 = S (S (S 3545521824)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tw2 : 550461480 = S 550461479.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tw3 : 3545521825 = S 3545521824.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E72ssxX : 550461480 = 1048576 * 524 + 1007656.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssxX : 1007656 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssxX : 550461480 / 1048576 = 524.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssxX E72ssxX). Qed.
Lemma M72ssxX : 550461480 mod 1048576 = 1007656.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssxX E72ssxX). Qed.
Lemma E72ssxY : 550461478 = 1048576 * 524 + 1007654.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssxY : 1007654 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssxY : 550461478 / 1048576 = 524.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssxY E72ssxY). Qed.
Lemma M72ssxY : 550461478 mod 1048576 = 1007654.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssxY E72ssxY). Qed.
Lemma E72ssx : 1007654 + 2 = 1007656.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM72ssx : 550461480 = S (S 550461478).
Proof.
  rewrite <- (ADD2S 550461478).
  rewrite (Nat.div_mod_eq 550461480 1048576) at 1.
  rewrite D72ssxX, M72ssxX.
  rewrite (Nat.div_mod_eq 550461478 1048576).
  rewrite D72ssxY, M72ssxY.
  rewrite <- Nat.add_assoc.
  rewrite (E72ssx).
  reflexivity.
Qed.
Lemma REP72x : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 550461478 ++ w
  = (1, 1) :: repeat (1, 2) 550461480 ++ w.
Proof. intro w. rewrite NUM72ssx. reflexivity. Qed.
Lemma NUM72tx1 : 60271750 = S (S (S 60271747)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tx2 : 9604577 = S 9604576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tx3 : 60271748 = S 60271747.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssy : 9604577 = S (S 9604575).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72y : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 9604575 ++ w
  = (1, 1) :: repeat (1, 2) 9604577 ++ w.
Proof. intro w. rewrite NUM72ssy. reflexivity. Qed.
Lemma NUM72ty1 : 1430714 = S (S (S 1430711)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ty2 : 186476 = S 186475.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ty3 : 1430712 = S 1430711.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssz : 186476 = S (S 186474).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72z : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 186474 ++ w
  = (1, 1) :: repeat (1, 2) 186476 ++ w.
Proof. intro w. rewrite NUM72ssz. reflexivity. Qed.
Lemma NUM72tz1 : 36613 = S (S (S 36610)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tz2 : 8717 = S 8716.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tz3 : 36611 = S 36610.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssaa : 392132 = S (S 392130).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72aa : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 392130 ++ w
  = (1, 1) :: repeat (1, 2) 392132 ++ w.
Proof. intro w. rewrite NUM72ssaa. reflexivity. Qed.
Lemma NUM72taa1 : 203914 = S (S (S 203911)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72taa2 : 11518 = S 11517.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72taa3 : 203912 = S 203911.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssab : 19209158 = S (S 19209156).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72ab : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 19209156 ++ w
  = (1, 1) :: repeat (1, 2) 19209158 ++ w.
Proof. intro w. rewrite NUM72ssab. reflexivity. Qed.
Lemma NUM72tab1 : 9878070 = S (S (S 9878067)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tab2 : 784267 = S 784266.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tab3 : 9878068 = S 9878067.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssac : 784267 = S (S 784265).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72ac : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 784265 ++ w
  = (1, 1) :: repeat (1, 2) 784267 ++ w.
Proof. intro w. rewrite NUM72ssac. reflexivity. Qed.
Lemma NUM72tac1 : 411483 = S (S (S 411480)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tac2 : 110903 = S 110902.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tac3 : 411481 = S 411480.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssad : 1758212 = S (S 1758210).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72ad : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1758210 ++ w
  = (1, 1) :: repeat (1, 2) 1758212 ++ w.
Proof. intro w. rewrite NUM72ssad. reflexivity. Qed.
Lemma NUM72tad1 : 1045533 = S (S (S 1045530)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tad2 : 138001 = S 138000.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tad3 : 1045531 = S 1045530.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssae : 276006 = S (S 276004).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72ae : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 276004 ++ w
  = (1, 1) :: repeat (1, 2) 276006 ++ w.
Proof. intro w. rewrite NUM72ssae. reflexivity. Qed.
Lemma NUM72tae1 : 142512 = S (S (S 142509)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tae2 : 10141 = S 10140.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tae3 : 142510 = S 142509.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E72ssafX : 1100922964 = 1048576 * 1049 + 966740.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssafX : 966740 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssafX : 1100922964 / 1048576 = 1049.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssafX E72ssafX). Qed.
Lemma M72ssafX : 1100922964 mod 1048576 = 966740.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssafX E72ssafX). Qed.
Lemma E72ssafY : 1100922962 = 1048576 * 1049 + 966738.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssafY : 966738 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssafY : 1100922962 / 1048576 = 1049.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssafY E72ssafY). Qed.
Lemma M72ssafY : 1100922962 mod 1048576 = 966738.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssafY E72ssafY). Qed.
Lemma E72ssaf : 966738 + 2 = 966740.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM72ssaf : 1100922964 = S (S 1100922962).
Proof.
  rewrite <- (ADD2S 1100922962).
  rewrite (Nat.div_mod_eq 1100922964 1048576) at 1.
  rewrite D72ssafX, M72ssafX.
  rewrite (Nat.div_mod_eq 1100922962 1048576).
  rewrite D72ssafY, M72ssafY.
  rewrite <- Nat.add_assoc.
  rewrite (E72ssaf).
  reflexivity.
Qed.
Lemma REP72af : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1100922962 ++ w
  = (1, 1) :: repeat (1, 2) 1100922964 ++ w.
Proof. intro w. rewrite NUM72ssaf. reflexivity. Qed.
Lemma NUM72taf1 : 553105755 = S (S (S 553105752)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72taf2 : 38418319 = S 38418318.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72taf3 : 553105753 = S 553105752.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssag : 38418319 = S (S 38418317).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72ag : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 38418317 ++ w
  = (1, 1) :: repeat (1, 2) 38418319 ++ w.
Proof. intro w. rewrite NUM72ssag. reflexivity. Qed.
Lemma NUM72tag1 : 24002265 = S (S (S 24002262)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tag2 : 3733941 = S 3733940.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tag3 : 24002263 = S 24002262.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssah : 3733941 = S (S 3733939).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72ah : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3733939 ++ w
  = (1, 1) :: repeat (1, 2) 3733941 ++ w.
Proof. intro w. rewrite NUM72ssah. reflexivity. Qed.
Lemma NUM72tah1 : 2310228 = S (S (S 2310225)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tah2 : 357251 = S 357250.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tah3 : 2310226 = S 2310225.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssai : 357251 = S (S 357249).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72ai : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 357249 ++ w
  = (1, 1) :: repeat (1, 2) 357251 ++ w.
Proof. intro w. rewrite NUM72ssai. reflexivity. Qed.
Lemma NUM72tai1 : 49963 = S (S (S 49960)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tai2 : 26498 = S 26497.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tai3 : 49961 = S 49960.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssaj : 764468 = S (S 764466).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72aj : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 764466 ++ w
  = (1, 1) :: repeat (1, 2) 764468 ++ w.
Proof. intro w. rewrite NUM72ssaj. reflexivity. Qed.
Lemma NUM72taj1 : 383749 = S (S (S 383746)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72taj2 : 3065 = S 3064.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72taj3 : 383747 = S 383746.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssak : 7467886 = S (S 7467884).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72ak : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 7467884 ++ w
  = (1, 1) :: repeat (1, 2) 7467886 ++ w.
Proof. intro w. rewrite NUM72ssak. reflexivity. Qed.
Lemma NUM72tak1 : 3800726 = S (S (S 3800723)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tak2 : 1700203 = S 1700202.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tak3 : 3800724 = S 3800723.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssal : 1700203 = S (S 1700201).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72al : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1700201 ++ w
  = (1, 1) :: repeat (1, 2) 1700203 ++ w.
Proof. intro w. rewrite NUM72ssal. reflexivity. Qed.
Lemma NUM72tal1 : 892818 = S (S (S 892815)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tal2 : 73646 = S 73645.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tal3 : 892816 = S 892815.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E72ssamX : 78435248 = 1048576 * 74 + 840624.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssamX : 840624 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssamX : 78435248 / 1048576 = 74.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssamX E72ssamX). Qed.
Lemma M72ssamX : 78435248 mod 1048576 = 840624.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssamX E72ssamX). Qed.
Lemma E72ssamY : 78435246 = 1048576 * 74 + 840622.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssamY : 840622 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssamY : 78435246 / 1048576 = 74.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssamY E72ssamY). Qed.
Lemma M72ssamY : 78435246 mod 1048576 = 840622.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssamY E72ssamY). Qed.
Lemma E72ssam : 840622 + 2 = 840624.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM72ssam : 78435248 = S (S 78435246).
Proof.
  rewrite <- (ADD2S 78435246).
  rewrite (Nat.div_mod_eq 78435248 1048576) at 1.
  rewrite D72ssamX, M72ssamX.
  rewrite (Nat.div_mod_eq 78435246 1048576).
  rewrite D72ssamY, M72ssamY.
  rewrite <- Nat.add_assoc.
  rewrite (E72ssam).
  reflexivity.
Qed.
Lemma REP72am : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 78435246 ++ w
  = (1, 1) :: repeat (1, 2) 78435248 ++ w.
Proof. intro w. rewrite NUM72ssam. reflexivity. Qed.
Lemma NUM72tam1 : 53354095 = S (S (S 53354092)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tam2 : 7868203 = S 7868202.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tam3 : 53354093 = S 53354092.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssan : 7868203 = S (S 7868201).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72an : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 7868201 ++ w
  = (1, 1) :: repeat (1, 2) 7868203 ++ w.
Proof. intro w. rewrite NUM72ssan. reflexivity. Qed.
Lemma NUM72tan1 : 3400409 = S (S (S 3400406)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tan2 : 2151132 = S 2151131.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tan3 : 3400407 = S 3400406.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E72ssaoX : 104929788254 = 1048576 * 100068 + 885086.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssaoX : 885086 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssaoX : 104929788254 / 1048576 = 100068.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssaoX E72ssaoX). Qed.
Lemma M72ssaoX : 104929788254 mod 1048576 = 885086.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssaoX E72ssaoX). Qed.
Lemma E72ssaoY : 104929788252 = 1048576 * 100068 + 885084.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssaoY : 885084 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssaoY : 104929788252 / 1048576 = 100068.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssaoY E72ssaoY). Qed.
Lemma M72ssaoY : 104929788252 mod 1048576 = 885084.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssaoY E72ssaoY). Qed.
Lemma E72ssao : 885084 + 2 = 885086.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM72ssao : 104929788254 = S (S 104929788252).
Proof.
  rewrite <- (ADD2S 104929788252).
  rewrite (Nat.div_mod_eq 104929788254 1048576) at 1.
  rewrite D72ssaoX, M72ssaoX.
  rewrite (Nat.div_mod_eq 104929788252 1048576).
  rewrite D72ssaoY, M72ssaoY.
  rewrite <- Nat.add_assoc.
  rewrite (E72ssao).
  reflexivity.
Qed.
Lemma REP72ao : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 104929788252 ++ w
  = (1, 1) :: repeat (1, 2) 104929788254 ++ w.
Proof. intro w. rewrite NUM72ssao. reflexivity. Qed.
Lemma NUM72tao1 : 63305312354 = S (S (S 63305312351)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tao2 : 11147023757 = S 11147023756.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tao3 : 63305312352 = S 63305312351.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E72ssapX : 11147023757 = 1048576 * 10630 + 660877.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssapX : 660877 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssapX : 11147023757 / 1048576 = 10630.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssapX E72ssapX). Qed.
Lemma M72ssapX : 11147023757 mod 1048576 = 660877.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssapX E72ssapX). Qed.
Lemma E72ssapY : 11147023755 = 1048576 * 10630 + 660875.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssapY : 660875 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssapY : 11147023755 / 1048576 = 10630.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssapY E72ssapY). Qed.
Lemma M72ssapY : 11147023755 mod 1048576 = 660875.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssapY E72ssapY). Qed.
Lemma E72ssap : 660875 + 2 = 660877.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM72ssap : 11147023757 = S (S 11147023755).
Proof.
  rewrite <- (ADD2S 11147023755).
  rewrite (Nat.div_mod_eq 11147023757 1048576) at 1.
  rewrite D72ssapX, M72ssapX.
  rewrite (Nat.div_mod_eq 11147023755 1048576).
  rewrite D72ssapY, M72ssapY.
  rewrite <- Nat.add_assoc.
  rewrite (E72ssap).
  reflexivity.
Qed.
Lemma REP72ap : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 11147023755 ++ w
  = (1, 1) :: repeat (1, 2) 11147023757 ++ w.
Proof. intro w. rewrite NUM72ssap. reflexivity. Qed.
Lemma NUM72tap1 : 7973379958 = S (S (S 7973379955)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tap2 : 1295411150 = S 1295411149.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tap3 : 7973379956 = S 7973379955.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E72ssaqX : 1295411150 = 1048576 * 1235 + 419790.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssaqX : 419790 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssaqX : 1295411150 / 1048576 = 1235.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssaqX E72ssaqX). Qed.
Lemma M72ssaqX : 1295411150 mod 1048576 = 419790.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssaqX E72ssaqX). Qed.
Lemma E72ssaqY : 1295411148 = 1048576 * 1235 + 419788.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssaqY : 419788 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssaqY : 1295411148 / 1048576 = 1235.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssaqY E72ssaqY). Qed.
Lemma M72ssaqY : 1295411148 mod 1048576 = 419788.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssaqY E72ssaqY). Qed.
Lemma E72ssaq : 419788 + 2 = 419790.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM72ssaq : 1295411150 = S (S 1295411148).
Proof.
  rewrite <- (ADD2S 1295411148).
  rewrite (Nat.div_mod_eq 1295411150 1048576) at 1.
  rewrite D72ssaqX, M72ssaqX.
  rewrite (Nat.div_mod_eq 1295411148 1048576).
  rewrite D72ssaqY, M72ssaqY.
  rewrite <- Nat.add_assoc.
  rewrite (E72ssaq).
  reflexivity.
Qed.
Lemma REP72aq : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1295411148 ++ w
  = (1, 1) :: repeat (1, 2) 1295411150 ++ w.
Proof. intro w. rewrite NUM72ssaq. reflexivity. Qed.
Lemma NUM72taq1 : 97572066 = S (S (S 97572063)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72taq2 : 10019335 = S 10019334.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72taq3 : 97572064 = S 97572063.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssar : 10019335 = S (S 10019333).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72ar : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 10019333 ++ w
  = (1, 1) :: repeat (1, 2) 10019335 ++ w.
Proof. intro w. rewrite NUM72ssar. reflexivity. Qed.
Lemma NUM72tar1 : 300567 = S (S (S 300564)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tar2 : 192232 = S 192231.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tar3 : 300565 = S 300564.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssas : 20339240 = S (S 20339238).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72as : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 20339238 ++ w
  = (1, 1) :: repeat (1, 2) 20339240 ++ w.
Proof. intro w. rewrite NUM72ssas. reflexivity. Qed.
Lemma NUM72tas1 : 10211567 = S (S (S 10211564)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tas2 : 27605 = S 27604.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tas3 : 10211565 = S 10211564.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssat : 268132 = S (S 268130).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72at : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 268130 ++ w
  = (1, 1) :: repeat (1, 2) 268132 ++ w.
Proof. intro w. rewrite NUM72ssat. reflexivity. Qed.
Lemma NUM72tat1 : 160371 = S (S (S 160368)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tat2 : 31093 = S 31092.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tat3 : 160369 = S 160368.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssau : 634450 = S (S 634448).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72au : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 634448 ++ w
  = (1, 1) :: repeat (1, 2) 634450 ++ w.
Proof. intro w. rewrite NUM72ssau. reflexivity. Qed.
Lemma NUM72tau1 : 330322 = S (S (S 330319)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tau2 : 33780 = S 33779.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tau3 : 330320 = S 330319.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssav : 1268904 = S (S 1268902).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72av : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1268902 ++ w
  = (1, 1) :: repeat (1, 2) 1268904 ++ w.
Proof. intro w. rewrite NUM72ssav. reflexivity. Qed.
Lemma NUM72tav1 : 739291 = S (S (S 739288)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tav2 : 157919 = S 157918.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tav3 : 739289 = S 739288.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E72ssawX : 2590822304 = 1048576 * 2470 + 839584.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssawX : 839584 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssawX : 2590822304 / 1048576 = 2470.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssawX E72ssawX). Qed.
Lemma M72ssawX : 2590822304 mod 1048576 = 839584.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssawX E72ssawX). Qed.
Lemma E72ssawY : 2590822302 = 1048576 * 2470 + 839582.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssawY : 839582 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssawY : 2590822302 / 1048576 = 2470.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssawY E72ssawY). Qed.
Lemma M72ssawY : 2590822302 mod 1048576 = 839582.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssawY E72ssawY). Qed.
Lemma E72ssaw : 839582 + 2 = 839584.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM72ssaw : 2590822304 = S (S 2590822302).
Proof.
  rewrite <- (ADD2S 2590822302).
  rewrite (Nat.div_mod_eq 2590822304 1048576) at 1.
  rewrite D72ssawX, M72ssawX.
  rewrite (Nat.div_mod_eq 2590822302 1048576).
  rewrite D72ssawY, M72ssawY.
  rewrite <- Nat.add_assoc.
  rewrite (E72ssaw).
  reflexivity.
Qed.
Lemma REP72aw : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2590822302 ++ w
  = (1, 1) :: repeat (1, 2) 2590822304 ++ w.
Proof. intro w. rewrite NUM72ssaw. reflexivity. Qed.
Lemma NUM72taw1 : 1332266061 = S (S (S 1332266058)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72taw2 : 46102011 = S 46102010.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72taw3 : 1332266059 = S 1332266058.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E72ssaxX : 46102011 = 1048576 * 43 + 1013243.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssaxX : 1013243 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssaxX : 46102011 / 1048576 = 43.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssaxX E72ssaxX). Qed.
Lemma M72ssaxX : 46102011 mod 1048576 = 1013243.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssaxX E72ssaxX). Qed.
Lemma E72ssaxY : 46102009 = 1048576 * 43 + 1013241.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssaxY : 1013241 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssaxY : 46102009 / 1048576 = 43.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssaxY E72ssaxY). Qed.
Lemma M72ssaxY : 46102009 mod 1048576 = 1013241.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssaxY E72ssaxY). Qed.
Lemma E72ssax : 1013241 + 2 = 1013243.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM72ssax : 46102011 = S (S 46102009).
Proof.
  rewrite <- (ADD2S 46102009).
  rewrite (Nat.div_mod_eq 46102011 1048576) at 1.
  rewrite D72ssaxX, M72ssaxX.
  rewrite (Nat.div_mod_eq 46102009 1048576).
  rewrite D72ssaxY, M72ssaxY.
  rewrite <- Nat.add_assoc.
  rewrite (E72ssax).
  reflexivity.
Qed.
Lemma REP72ax : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 46102009 ++ w
  = (1, 1) :: repeat (1, 2) 46102011 ++ w.
Proof. intro w. rewrite NUM72ssax. reflexivity. Qed.
Lemma NUM72tax1 : 23300502 = S (S (S 23300499)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tax2 : 1644654 = S 1644653.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tax3 : 23300500 = S 23300499.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssay : 1644654 = S (S 1644652).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72ay : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1644652 ++ w
  = (1, 1) :: repeat (1, 2) 1644654 ++ w.
Proof. intro w. rewrite NUM72ssay. reflexivity. Qed.
Lemma NUM72tay1 : 191581 = S (S (S 191578)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tay2 : 18686 = S 18685.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tay3 : 191579 = S 191578.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssaz : 3359064 = S (S 3359062).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72az : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3359062 ++ w
  = (1, 1) :: repeat (1, 2) 3359064 ++ w.
Proof. intro w. rewrite NUM72ssaz. reflexivity. Qed.
Lemma NUM72taz1 : 1736054 = S (S (S 1736051)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72taz2 : 50850 = S 50849.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72taz3 : 1736052 = S 1736051.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssba : 207744 = S (S 207742).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72ba : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 207742 ++ w
  = (1, 1) :: repeat (1, 2) 207744 ++ w.
Proof. intro w. rewrite NUM72ssba. reflexivity. Qed.
Lemma NUM72tba1 : 104521 = S (S (S 104518)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tba2 : 30527 = S 30526.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tba3 : 104519 = S 104518.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssbb : 458956 = S (S 458954).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72bb : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 458954 ++ w
  = (1, 1) :: repeat (1, 2) 458956 ++ w.
Proof. intro w. rewrite NUM72ssbb. reflexivity. Qed.
Lemma NUM72tbb1 : 268802 = S (S (S 268799)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbb2 : 44198 = S 44197.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbb3 : 268800 = S 268799.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E72ssbcX : 92204026 = 1048576 * 87 + 977914.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssbcX : 977914 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssbcX : 92204026 / 1048576 = 87.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssbcX E72ssbcX). Qed.
Lemma M72ssbcX : 92204026 mod 1048576 = 977914.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssbcX E72ssbcX). Qed.
Lemma E72ssbcY : 92204024 = 1048576 * 87 + 977912.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssbcY : 977912 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssbcY : 92204024 / 1048576 = 87.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssbcY E72ssbcY). Qed.
Lemma M72ssbcY : 92204024 mod 1048576 = 977912.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssbcY E72ssbcY). Qed.
Lemma E72ssbc : 977912 + 2 = 977914.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM72ssbc : 92204026 = S (S 92204024).
Proof.
  rewrite <- (ADD2S 92204024).
  rewrite (Nat.div_mod_eq 92204026 1048576) at 1.
  rewrite D72ssbcX, M72ssbcX.
  rewrite (Nat.div_mod_eq 92204024 1048576).
  rewrite D72ssbcY, M72ssbcY.
  rewrite <- Nat.add_assoc.
  rewrite (E72ssbc).
  reflexivity.
Qed.
Lemma REP72bc : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 92204024 ++ w
  = (1, 1) :: repeat (1, 2) 92204026 ++ w.
Proof. intro w. rewrite NUM72ssbc. reflexivity. Qed.
Lemma NUM72tbc1 : 59395072 = S (S (S 59395069)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbc2 : 6718131 = S 6718130.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbc3 : 59395070 = S 59395069.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssbd : 6718131 = S (S 6718129).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72bd : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 6718129 ++ w
  = (1, 1) :: repeat (1, 2) 6718131 ++ w.
Proof. intro w. rewrite NUM72ssbd. reflexivity. Qed.
Lemma NUM72tbd1 : 3452269 = S (S (S 3452266)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbd2 : 917915 = S 917914.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbd3 : 3452267 = S 3452266.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssbe : 917915 = S (S 917913).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72be : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 917913 ++ w
  = (1, 1) :: repeat (1, 2) 917915 ++ w.
Proof. intro w. rewrite NUM72ssbe. reflexivity. Qed.
Lemma NUM72tbe1 : 639359 = S (S (S 639356)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbe2 : 95343 = S 95342.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbe3 : 639357 = S 639356.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssbf : 208256 = S (S 208254).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72bf : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 208254 ++ w
  = (1, 1) :: repeat (1, 2) 208256 ++ w.
Proof. intro w. rewrite NUM72ssbf. reflexivity. Qed.
Lemma NUM72tbf1 : 113883 = S (S (S 113880)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbf2 : 10130 = S 10129.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbf3 : 113881 = S 113880.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssbg : 15052702 = S (S 15052700).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72bg : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 15052700 ++ w
  = (1, 1) :: repeat (1, 2) 15052702 ++ w.
Proof. intro w. rewrite NUM72ssbg. reflexivity. Qed.
Lemma NUM72tbg1 : 8586121 = S (S (S 8586118)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbg2 : 1387521 = S 1387520.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbg3 : 8586119 = S 8586118.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssbh : 1387521 = S (S 1387519).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72bh : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1387519 ++ w
  = (1, 1) :: repeat (1, 2) 1387521 ++ w.
Proof. intro w. rewrite NUM72ssbh. reflexivity. Qed.
Lemma NUM72tbh1 : 254560 = S (S (S 254557)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbh2 : 23812 = S 23811.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbh3 : 254558 = S 254557.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssbi : 2775046 = S (S 2775044).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72bi : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2775044 ++ w
  = (1, 1) :: repeat (1, 2) 2775046 ++ w.
Proof. intro w. rewrite NUM72ssbi. reflexivity. Qed.
Lemma NUM72tbi1 : 1499196 = S (S (S 1499193)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbi2 : 96013 = S 96012.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbi3 : 1499194 = S 1499193.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssbj : 192030 = S (S 192028).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72bj : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 192028 ++ w
  = (1, 1) :: repeat (1, 2) 192030 ++ w.
Proof. intro w. rewrite NUM72ssbj. reflexivity. Qed.
Lemma NUM72tbj1 : 107486 = S (S (S 107483)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbj2 : 35003 = S 35002.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbj3 : 107484 = S 107483.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssbk : 384064 = S (S 384062).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72bk : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 384062 ++ w
  = (1, 1) :: repeat (1, 2) 384064 ++ w.
Proof. intro w. rewrite NUM72ssbk. reflexivity. Qed.
Lemma NUM72tbk1 : 229507 = S (S (S 229504)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbk2 : 73477 = S 73476.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbk3 : 229505 = S 229504.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E72ssblX : 184408056 = 1048576 * 175 + 907256.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssblX : 907256 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssblX : 184408056 / 1048576 = 175.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssblX E72ssblX). Qed.
Lemma M72ssblX : 184408056 mod 1048576 = 907256.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssblX E72ssblX). Qed.
Lemma E72ssblY : 184408054 = 1048576 * 175 + 907254.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT72ssblY : 907254 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D72ssblY : 184408054 / 1048576 = 175.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT72ssblY E72ssblY). Qed.
Lemma M72ssblY : 184408054 mod 1048576 = 907254.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT72ssblY E72ssblY). Qed.
Lemma E72ssbl : 907254 + 2 = 907256.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM72ssbl : 184408056 = S (S 184408054).
Proof.
  rewrite <- (ADD2S 184408054).
  rewrite (Nat.div_mod_eq 184408056 1048576) at 1.
  rewrite D72ssblX, M72ssblX.
  rewrite (Nat.div_mod_eq 184408054 1048576).
  rewrite D72ssblY, M72ssblY.
  rewrite <- Nat.add_assoc.
  rewrite (E72ssbl).
  reflexivity.
Qed.
Lemma REP72bl : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 184408054 ++ w
  = (1, 1) :: repeat (1, 2) 184408056 ++ w.
Proof. intro w. rewrite NUM72ssbl. reflexivity. Qed.
Lemma NUM72tbl1 : 108057427 = S (S (S 108057424)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbl2 : 30366389 = S 30366388.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbl3 : 108057425 = S 108057424.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssbm : 30366389 = S (S 30366387).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72bm : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 30366387 ++ w
  = (1, 1) :: repeat (1, 2) 30366389 ++ w.
Proof. intro w. rewrite NUM72ssbm. reflexivity. Qed.
Lemma NUM72tbm1 : 20602798 = S (S (S 20602795)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbm2 : 2930021 = S 2930020.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbm3 : 20602796 = S 20602795.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssbn : 2930021 = S (S 2930019).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72bn : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2930019 ++ w
  = (1, 1) :: repeat (1, 2) 2930021 ++ w.
Proof. intro w. rewrite NUM72ssbn. reflexivity. Qed.
Lemma NUM72tbn1 : 850681 = S (S (S 850678)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbn2 : 562864 = S 562863.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbn3 : 850679 = S 850678.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssbo : 6710726 = S (S 6710724).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72bo : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 6710724 ++ w
  = (1, 1) :: repeat (1, 2) 6710726 ++ w.
Proof. intro w. rewrite NUM72ssbo. reflexivity. Qed.
Lemma NUM72tbo1 : 3492885 = S (S (S 3492882)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbo2 : 90915 = S 90914.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbo3 : 3492883 = S 3492882.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssbp : 181834 = S (S 181832).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72bp : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 181832 ++ w
  = (1, 1) :: repeat (1, 2) 181834 ++ w.
Proof. intro w. rewrite NUM72ssbp. reflexivity. Qed.
Lemma NUM72tbp1 : 93686 = S (S (S 93683)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbp2 : 3399 = S 3398.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbp3 : 93684 = S 93683.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssbq : 363672 = S (S 363670).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72bq : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 363670 ++ w
  = (1, 1) :: repeat (1, 2) 363672 ++ w.
Proof. intro w. rewrite NUM72ssbq. reflexivity. Qed.
Lemma NUM72tbq1 : 221071 = S (S (S 221068)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbq2 : 33975 = S 33974.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbq3 : 221069 = S 221068.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72ssbr : 880466 = S (S 880464).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP72br : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 880464 ++ w
  = (1, 1) :: repeat (1, 2) 880466 ++ w.
Proof. intro w. rewrite NUM72ssbr. reflexivity. Qed.
Lemma NUM72tbr1 : 441558 = S (S (S 441555)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbr2 : 43557 = S 43556.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM72tbr3 : 441556 = S 441555.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
