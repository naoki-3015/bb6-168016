Require Import List Arith Lia.
Require Import Grind37h.

(* Factored list identities for the PX2A steps of           *)
(* CASCADE69 whose produced (1, 2)s merge into a spine      *)
(* repeat of length > 175000 (auto-detected by gen69.py).   *)
Lemma E69ssaX : 52629703876 = 1048576 * 50191 + 625860.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT69ssaX : 625860 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D69ssaX : 52629703876 / 1048576 = 50191.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69ssaX E69ssaX). Qed.
Lemma M69ssaX : 52629703876 mod 1048576 = 625860.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69ssaX E69ssaX). Qed.
Lemma E69ssaY : 52629703874 = 1048576 * 50191 + 625858.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT69ssaY : 625858 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D69ssaY : 52629703874 / 1048576 = 50191.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69ssaY E69ssaY). Qed.
Lemma M69ssaY : 52629703874 mod 1048576 = 625858.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69ssaY E69ssaY). Qed.
Lemma E69ssa : 625858 + 2 = 625860.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM69ssa : 52629703876 = S (S 52629703874).
Proof.
  rewrite <- (ADD2S 52629703874).
  rewrite (Nat.div_mod_eq 52629703876 1048576) at 1.
  rewrite D69ssaX, M69ssaX.
  rewrite (Nat.div_mod_eq 52629703874 1048576).
  rewrite D69ssaY, M69ssaY.
  rewrite <- Nat.add_assoc.
  rewrite (E69ssa).
  reflexivity.
Qed.
Lemma REP69a : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 52629703874 ++ w
  = (1, 1) :: repeat (1, 2) 52629703876 ++ w.
Proof. intro w. rewrite NUM69ssa. reflexivity. Qed.
Lemma NUM69ta1 : 31124249834 = S (S (S 31124249831)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ta2 : 4658305774 = S 4658305773.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ta3 : 31124249832 = S 31124249831.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E69ssbX : 4658305774 = 1048576 * 4442 + 531182.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT69ssbX : 531182 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D69ssbX : 4658305774 / 1048576 = 4442.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69ssbX E69ssbX). Qed.
Lemma M69ssbX : 4658305774 mod 1048576 = 531182.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69ssbX E69ssbX). Qed.
Lemma E69ssbY : 4658305772 = 1048576 * 4442 + 531180.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT69ssbY : 531180 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D69ssbY : 4658305772 / 1048576 = 4442.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69ssbY E69ssbY). Qed.
Lemma M69ssbY : 4658305772 mod 1048576 = 531180.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69ssbY E69ssbY). Qed.
Lemma E69ssb : 531180 + 2 = 531182.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM69ssb : 4658305774 = S (S 4658305772).
Proof.
  rewrite <- (ADD2S 4658305772).
  rewrite (Nat.div_mod_eq 4658305774 1048576) at 1.
  rewrite D69ssbX, M69ssbX.
  rewrite (Nat.div_mod_eq 4658305772 1048576).
  rewrite D69ssbY, M69ssbY.
  rewrite <- Nat.add_assoc.
  rewrite (E69ssb).
  reflexivity.
Qed.
Lemma REP69b : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4658305772 ++ w
  = (1, 1) :: repeat (1, 2) 4658305774 ++ w.
Proof. intro w. rewrite NUM69ssb. reflexivity. Qed.
Lemma NUM69tb1 : 799795985 = S (S (S 799795982)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tb2 : 506611408 = S 506611407.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tb3 : 799795983 = S 799795982.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E69sscX : 10116407536 = 1048576 * 9647 + 794864.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT69sscX : 794864 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D69sscX : 10116407536 / 1048576 = 9647.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69sscX E69sscX). Qed.
Lemma M69sscX : 10116407536 mod 1048576 = 794864.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69sscX E69sscX). Qed.
Lemma E69sscY : 10116407534 = 1048576 * 9647 + 794862.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT69sscY : 794862 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D69sscY : 10116407534 / 1048576 = 9647.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69sscY E69sscY). Qed.
Lemma M69sscY : 10116407534 mod 1048576 = 794862.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69sscY E69sscY). Qed.
Lemma E69ssc : 794862 + 2 = 794864.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM69ssc : 10116407536 = S (S 10116407534).
Proof.
  rewrite <- (ADD2S 10116407534).
  rewrite (Nat.div_mod_eq 10116407536 1048576) at 1.
  rewrite D69sscX, M69sscX.
  rewrite (Nat.div_mod_eq 10116407534 1048576).
  rewrite D69sscY, M69sscY.
  rewrite <- Nat.add_assoc.
  rewrite (E69ssc).
  reflexivity.
Qed.
Lemma REP69c : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 10116407534 ++ w
  = (1, 1) :: repeat (1, 2) 10116407536 ++ w.
Proof. intro w. rewrite NUM69ssc. reflexivity. Qed.
Lemma NUM69tc1 : 5164917182 = S (S (S 5164917179)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tc2 : 65147335 = S 65147334.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tc3 : 5164917180 = S 5164917179.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E69ssdX : 65147335 = 1048576 * 62 + 135623.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT69ssdX : 135623 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D69ssdX : 65147335 / 1048576 = 62.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69ssdX E69ssdX). Qed.
Lemma M69ssdX : 65147335 mod 1048576 = 135623.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69ssdX E69ssdX). Qed.
Lemma E69ssdY : 65147333 = 1048576 * 62 + 135621.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT69ssdY : 135621 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D69ssdY : 65147333 / 1048576 = 62.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69ssdY E69ssdY). Qed.
Lemma M69ssdY : 65147333 mod 1048576 = 135621.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69ssdY E69ssdY). Qed.
Lemma E69ssd : 135621 + 2 = 135623.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM69ssd : 65147335 = S (S 65147333).
Proof.
  rewrite <- (ADD2S 65147333).
  rewrite (Nat.div_mod_eq 65147335 1048576) at 1.
  rewrite D69ssdX, M69ssdX.
  rewrite (Nat.div_mod_eq 65147333 1048576).
  rewrite D69ssdY, M69ssdY.
  rewrite <- Nat.add_assoc.
  rewrite (E69ssd).
  reflexivity.
Qed.
Lemma REP69d : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 65147333 ++ w
  = (1, 1) :: repeat (1, 2) 65147335 ++ w.
Proof. intro w. rewrite NUM69ssd. reflexivity. Qed.
Lemma NUM69td1 : 18363891 = S (S (S 18363888)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69td2 : 10856905 = S 10856904.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69td3 : 18363889 = S 18363888.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E69sseX : 148658564 = 1048576 * 141 + 809348.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT69sseX : 809348 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D69sseX : 148658564 / 1048576 = 141.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69sseX E69sseX). Qed.
Lemma M69sseX : 148658564 mod 1048576 = 809348.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69sseX E69sseX). Qed.
Lemma E69sseY : 148658562 = 1048576 * 141 + 809346.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT69sseY : 809346 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D69sseY : 148658562 / 1048576 = 141.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69sseY E69sseY). Qed.
Lemma M69sseY : 148658562 mod 1048576 = 809346.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69sseY E69sseY). Qed.
Lemma E69sse : 809346 + 2 = 809348.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM69sse : 148658564 = S (S 148658562).
Proof.
  rewrite <- (ADD2S 148658562).
  rewrite (Nat.div_mod_eq 148658564 1048576) at 1.
  rewrite D69sseX, M69sseX.
  rewrite (Nat.div_mod_eq 148658562 1048576).
  rewrite D69sseY, M69sseY.
  rewrite <- Nat.add_assoc.
  rewrite (E69sse).
  reflexivity.
Qed.
Lemma REP69e : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 148658562 ++ w
  = (1, 1) :: repeat (1, 2) 148658564 ++ w.
Proof. intro w. rewrite NUM69sse. reflexivity. Qed.
Lemma NUM69te1 : 76004240 = S (S (S 76004237)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69te2 : 1852879 = S 1852878.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69te3 : 76004238 = S 76004237.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssf : 1852879 = S (S 1852877).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69f : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1852877 ++ w
  = (1, 1) :: repeat (1, 2) 1852879 ++ w.
Proof. intro w. rewrite NUM69ssf. reflexivity. Qed.
Lemma NUM69tf1 : 1143805 = S (S (S 1143802)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tf2 : 224399 = S 224398.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tf3 : 1143803 = S 1143802.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssg : 224399 = S (S 224397).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69g : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 224397 ++ w
  = (1, 1) :: repeat (1, 2) 224399 ++ w.
Proof. intro w. rewrite NUM69ssg. reflexivity. Qed.
Lemma NUM69tg1 : 127988 = S (S (S 127985)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tg2 : 12326 = S 12325.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tg3 : 127986 = S 127985.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssh : 4400766 = S (S 4400764).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69h : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4400764 ++ w
  = (1, 1) :: repeat (1, 2) 4400766 ++ w.
Proof. intro w. rewrite NUM69ssh. reflexivity. Qed.
Lemma NUM69th1 : 2301681 = S (S (S 2301678)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69th2 : 278418 = S 278417.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69th3 : 2301679 = S 2301678.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssi : 278418 = S (S 278416).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69i : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 278416 ++ w
  = (1, 1) :: repeat (1, 2) 278418 ++ w.
Proof. intro w. rewrite NUM69ssi. reflexivity. Qed.
Lemma NUM69ti1 : 56159 = S (S (S 56156)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ti2 : 29278 = S 29277.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ti3 : 56157 = S 56156.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssj : 612998 = S (S 612996).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69j : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 612996 ++ w
  = (1, 1) :: repeat (1, 2) 612998 ++ w.
Proof. intro w. rewrite NUM69ssj. reflexivity. Qed.
Lemma NUM69tj1 : 307696 = S (S (S 307693)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tj2 : 2518 = S 2517.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tj3 : 307694 = S 307693.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssk : 9320380 = S (S 9320378).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69k : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 9320378 ++ w
  = (1, 1) :: repeat (1, 2) 9320380 ++ w.
Proof. intro w. rewrite NUM69ssk. reflexivity. Qed.
Lemma NUM69tk1 : 5626766 = S (S (S 5626763)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tk2 : 756791 = S 756790.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tk3 : 5626764 = S 5626763.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssl : 756791 = S (S 756789).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69l : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 756789 ++ w
  = (1, 1) :: repeat (1, 2) 756791 ++ w.
Proof. intro w. rewrite NUM69ssl. reflexivity. Qed.
Lemma NUM69tl1 : 87847 = S (S (S 87844)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tl2 : 44783 = S 44782.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tl3 : 87845 = S 87844.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssm : 1601432 = S (S 1601430).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69m : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1601430 ++ w
  = (1, 1) :: repeat (1, 2) 1601432 ++ w.
Proof. intro w. rewrite NUM69ssm. reflexivity. Qed.
Lemma NUM69tm1 : 801574 = S (S (S 801571)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tm2 : 19103 = S 19102.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tm3 : 801572 = S 801571.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssn : 196352 = S (S 196350).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69n : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 196350 ++ w
  = (1, 1) :: repeat (1, 2) 196352 ++ w.
Proof. intro w. rewrite NUM69ssn. reflexivity. Qed.
Lemma NUM69tn1 : 117243 = S (S (S 117240)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tn2 : 26011 = S 26010.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tn3 : 117241 = S 117240.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69sso : 18640764 = S (S 18640762).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69o : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 18640762 ++ w
  = (1, 1) :: repeat (1, 2) 18640764 ++ w.
Proof. intro w. rewrite NUM69sso. reflexivity. Qed.
Lemma NUM69to1 : 10230695 = S (S (S 10230692)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69to2 : 3202867 = S 3202866.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69to3 : 10230693 = S 10230692.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssp : 3202867 = S (S 3202865).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69p : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3202865 ++ w
  = (1, 1) :: repeat (1, 2) 3202867 ++ w.
Proof. intro w. rewrite NUM69ssp. reflexivity. Qed.
Lemma NUM69tp1 : 1685219 = S (S (S 1685216)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tp2 : 457925 = S 457924.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tp3 : 1685217 = S 1685216.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssq : 457925 = S (S 457923).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69q : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 457923 ++ w
  = (1, 1) :: repeat (1, 2) 457925 ++ w.
Proof. intro w. rewrite NUM69ssq. reflexivity. Qed.
Lemma NUM69tq1 : 248378 = S (S (S 248375)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tq2 : 28104 = S 28103.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tq3 : 248376 = S 248375.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E69ssrX : 297317132 = 1048576 * 283 + 570124.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT69ssrX : 570124 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D69ssrX : 297317132 / 1048576 = 283.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69ssrX E69ssrX). Qed.
Lemma M69ssrX : 297317132 mod 1048576 = 570124.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69ssrX E69ssrX). Qed.
Lemma E69ssrY : 297317130 = 1048576 * 283 + 570122.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT69ssrY : 570122 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D69ssrY : 297317130 / 1048576 = 283.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69ssrY E69ssrY). Qed.
Lemma M69ssrY : 297317130 mod 1048576 = 570122.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69ssrY E69ssrY). Qed.
Lemma E69ssr : 570122 + 2 = 570124.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM69ssr : 297317132 = S (S 297317130).
Proof.
  rewrite <- (ADD2S 297317130).
  rewrite (Nat.div_mod_eq 297317132 1048576) at 1.
  rewrite D69ssrX, M69ssrX.
  rewrite (Nat.div_mod_eq 297317130 1048576).
  rewrite D69ssrY, M69ssrY.
  rewrite <- Nat.add_assoc.
  rewrite (E69ssr).
  reflexivity.
Qed.
Lemma REP69r : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 297317130 ++ w
  = (1, 1) :: repeat (1, 2) 297317132 ++ w.
Proof. intro w. rewrite NUM69ssr. reflexivity. Qed.
Lemma NUM69tr1 : 156233217 = S (S (S 156233214)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tr2 : 41106489 = S 41106488.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tr3 : 156233215 = S 156233214.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E69sssX : 41106489 = 1048576 * 39 + 212025.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT69sssX : 212025 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D69sssX : 41106489 / 1048576 = 39.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69sssX E69sssX). Qed.
Lemma M69sssX : 41106489 mod 1048576 = 212025.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69sssX E69sssX). Qed.
Lemma E69sssY : 41106487 = 1048576 * 39 + 212023.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT69sssY : 212023 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D69sssY : 41106487 / 1048576 = 39.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69sssY E69sssY). Qed.
Lemma M69sssY : 41106487 mod 1048576 = 212023.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69sssY E69sssY). Qed.
Lemma E69sss : 212023 + 2 = 212025.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM69sss : 41106489 = S (S 41106487).
Proof.
  rewrite <- (ADD2S 41106487).
  rewrite (Nat.div_mod_eq 41106489 1048576) at 1.
  rewrite D69sssX, M69sssX.
  rewrite (Nat.div_mod_eq 41106487 1048576).
  rewrite D69sssY, M69sssY.
  rewrite <- Nat.add_assoc.
  rewrite (E69sss).
  reflexivity.
Qed.
Lemma REP69s : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 41106487 ++ w
  = (1, 1) :: repeat (1, 2) 41106489 ++ w.
Proof. intro w. rewrite NUM69sss. reflexivity. Qed.
Lemma NUM69ts1 : 25815868 = S (S (S 25815865)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ts2 : 4118721 = S 4118720.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ts3 : 25815866 = S 25815865.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69sst : 4118721 = S (S 4118719).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69t : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4118719 ++ w
  = (1, 1) :: repeat (1, 2) 4118721 ++ w.
Proof. intro w. rewrite NUM69sst. reflexivity. Qed.
Lemma NUM69tt1 : 517598 = S (S (S 517595)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tt2 : 138397 = S 138396.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tt3 : 517596 = S 517595.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssu : 8237446 = S (S 8237444).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69u : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 8237444 ++ w
  = (1, 1) :: repeat (1, 2) 8237446 ++ w.
Proof. intro w. rewrite NUM69ssu. reflexivity. Qed.
Lemma NUM69tu1 : 4359522 = S (S (S 4359519)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tu2 : 276797 = S 276796.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tu3 : 4359520 = S 4359519.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssv : 276797 = S (S 276795).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69v : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 276795 ++ w
  = (1, 1) :: repeat (1, 2) 276797 ++ w.
Proof. intro w. rewrite NUM69ssv. reflexivity. Qed.
Lemma NUM69tv1 : 150776 = S (S (S 150773)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tv2 : 47819 = S 47818.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tv3 : 150774 = S 150773.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssw : 553598 = S (S 553596).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69w : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 553596 ++ w
  = (1, 1) :: repeat (1, 2) 553598 ++ w.
Proof. intro w. rewrite NUM69ssw. reflexivity. Qed.
Lemma NUM69tw1 : 331932 = S (S (S 331929)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tw2 : 105047 = S 105046.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tw3 : 331930 = S 331929.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssx : 1107200 = S (S 1107198).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69x : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1107198 ++ w
  = (1, 1) :: repeat (1, 2) 1107200 ++ w.
Proof. intro w. rewrite NUM69ssx. reflexivity. Qed.
Lemma NUM69tx1 : 675433 = S (S (S 675430)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tx2 : 218729 = S 218728.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tx3 : 675431 = S 675430.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssy : 218729 = S (S 218727).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69y : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 218727 ++ w
  = (1, 1) :: repeat (1, 2) 218729 ++ w.
Proof. intro w. rewrite NUM69ssy. reflexivity. Qed.
Lemma NUM69ty1 : 142527 = S (S (S 142524)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ty2 : 19271 = S 19270.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ty3 : 142525 = S 142524.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E69sszX : 668654504 = 1048576 * 637 + 711592.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT69sszX : 711592 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D69sszX : 668654504 / 1048576 = 637.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69sszX E69sszX). Qed.
Lemma M69sszX : 668654504 mod 1048576 = 711592.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69sszX E69sszX). Qed.
Lemma E69sszY : 668654502 = 1048576 * 637 + 711590.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT69sszY : 711590 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D69sszY : 668654502 / 1048576 = 637.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69sszY E69sszY). Qed.
Lemma M69sszY : 668654502 mod 1048576 = 711590.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69sszY E69sszY). Qed.
Lemma E69ssz : 711590 + 2 = 711592.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM69ssz : 668654504 = S (S 668654502).
Proof.
  rewrite <- (ADD2S 668654502).
  rewrite (Nat.div_mod_eq 668654504 1048576) at 1.
  rewrite D69sszX, M69sszX.
  rewrite (Nat.div_mod_eq 668654502 1048576).
  rewrite D69sszY, M69sszY.
  rewrite <- Nat.add_assoc.
  rewrite (E69ssz).
  reflexivity.
Qed.
Lemma REP69z : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 668654502 ++ w
  = (1, 1) :: repeat (1, 2) 668654504 ++ w.
Proof. intro w. rewrite NUM69ssz. reflexivity. Qed.
Lemma NUM69tz1 : 379530114 = S (S (S 379530111)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tz2 : 42210018 = S 42210017.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tz3 : 379530112 = S 379530111.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E69ssaaX : 42210018 = 1048576 * 40 + 266978.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT69ssaaX : 266978 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D69ssaaX : 42210018 / 1048576 = 40.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69ssaaX E69ssaaX). Qed.
Lemma M69ssaaX : 42210018 mod 1048576 = 266978.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69ssaaX E69ssaaX). Qed.
Lemma E69ssaaY : 42210016 = 1048576 * 40 + 266976.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT69ssaaY : 266976 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D69ssaaY : 42210016 / 1048576 = 40.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69ssaaY E69ssaaY). Qed.
Lemma M69ssaaY : 42210016 mod 1048576 = 266976.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69ssaaY E69ssaaY). Qed.
Lemma E69ssaa : 266976 + 2 = 266978.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM69ssaa : 42210018 = S (S 42210016).
Proof.
  rewrite <- (ADD2S 42210016).
  rewrite (Nat.div_mod_eq 42210018 1048576) at 1.
  rewrite D69ssaaX, M69ssaaX.
  rewrite (Nat.div_mod_eq 42210016 1048576).
  rewrite D69ssaaY, M69ssaaY.
  rewrite <- Nat.add_assoc.
  rewrite (E69ssaa).
  reflexivity.
Qed.
Lemma REP69aa : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 42210016 ++ w
  = (1, 1) :: repeat (1, 2) 42210018 ++ w.
Proof. intro w. rewrite NUM69ssaa. reflexivity. Qed.
Lemma NUM69taa1 : 16474895 = S (S (S 16474892)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69taa2 : 8721771 = S 8721770.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69taa3 : 16474893 = S 16474892.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E69ssabX : 100894934 = 1048576 * 96 + 231638.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT69ssabX : 231638 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D69ssabX : 100894934 / 1048576 = 96.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69ssabX E69ssabX). Qed.
Lemma M69ssabX : 100894934 mod 1048576 = 231638.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69ssabX E69ssabX). Qed.
Lemma E69ssabY : 100894932 = 1048576 * 96 + 231636.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT69ssabY : 231636 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D69ssabY : 100894932 / 1048576 = 96.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69ssabY E69ssabY). Qed.
Lemma M69ssabY : 100894932 mod 1048576 = 231636.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69ssabY E69ssabY). Qed.
Lemma E69ssab : 231636 + 2 = 231638.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM69ssab : 100894934 = S (S 100894932).
Proof.
  rewrite <- (ADD2S 100894932).
  rewrite (Nat.div_mod_eq 100894934 1048576) at 1.
  rewrite D69ssabX, M69ssabX.
  rewrite (Nat.div_mod_eq 100894932 1048576).
  rewrite D69ssabY, M69ssabY.
  rewrite <- Nat.add_assoc.
  rewrite (E69ssab).
  reflexivity.
Qed.
Lemma REP69ab : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 100894932 ++ w
  = (1, 1) :: repeat (1, 2) 100894934 ++ w.
Proof. intro w. rewrite NUM69ssab. reflexivity. Qed.
Lemma NUM69tab1 : 50931789 = S (S (S 50931786)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tab2 : 2452375 = S 2452374.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tab3 : 50931787 = S 50931786.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssac : 2452375 = S (S 2452373).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69ac : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2452373 ++ w
  = (1, 1) :: repeat (1, 2) 2452375 ++ w.
Proof. intro w. rewrite NUM69ssac. reflexivity. Qed.
Lemma NUM69tac1 : 1561522 = S (S (S 1561519)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tac2 : 308009 = S 308008.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tac3 : 1561520 = S 1561519.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssad : 308009 = S (S 308007).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69ad : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 308007 ++ w
  = (1, 1) :: repeat (1, 2) 308009 ++ w.
Proof. intro w. rewrite NUM69ssad. reflexivity. Qed.
Lemma NUM69tad1 : 54920 = S (S (S 54917)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tad2 : 7971 = S 7970.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tad3 : 54918 = S 54917.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssae : 4904754 = S (S 4904752).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69ae : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4904752 ++ w
  = (1, 1) :: repeat (1, 2) 4904754 ++ w.
Proof. intro w. rewrite NUM69ssae. reflexivity. Qed.
Lemma NUM69tae1 : 3397876 = S (S (S 3397873)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tae2 : 616021 = S 616020.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tae3 : 3397874 = S 3397873.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssaf : 616021 = S (S 616019).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69af : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 616019 ++ w
  = (1, 1) :: repeat (1, 2) 616021 ++ w.
Proof. intro w. rewrite NUM69ssaf. reflexivity. Qed.
Lemma NUM69taf1 : 312678 = S (S (S 312675)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69taf2 : 37115 = S 37114.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69taf3 : 312676 = S 312675.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssag : 9809512 = S (S 9809510).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69ag : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 9809510 ++ w
  = (1, 1) :: repeat (1, 2) 9809512 ++ w.
Proof. intro w. rewrite NUM69ssag. reflexivity. Qed.
Lemma NUM69tag1 : 7070585 = S (S (S 7070582)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tag2 : 1232045 = S 1232044.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tag3 : 7070583 = S 7070582.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssah : 1232045 = S (S 1232043).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69ah : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1232043 ++ w
  = (1, 1) :: repeat (1, 2) 1232045 ++ w.
Proof. intro w. rewrite NUM69ssah. reflexivity. Qed.
Lemma NUM69tah1 : 705996 = S (S (S 705993)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tah2 : 148471 = S 148470.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tah3 : 705994 = S 705993.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E69ssaiX : 1337309012 = 1048576 * 1275 + 374612.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT69ssaiX : 374612 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D69ssaiX : 1337309012 / 1048576 = 1275.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69ssaiX E69ssaiX). Qed.
Lemma M69ssaiX : 1337309012 mod 1048576 = 374612.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69ssaiX E69ssaiX). Qed.
Lemma E69ssaiY : 1337309010 = 1048576 * 1275 + 374610.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT69ssaiY : 374610 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D69ssaiY : 1337309010 / 1048576 = 1275.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69ssaiY E69ssaiY). Qed.
Lemma M69ssaiY : 1337309010 mod 1048576 = 374610.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69ssaiY E69ssaiY). Qed.
Lemma E69ssai : 374610 + 2 = 374612.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM69ssai : 1337309012 = S (S 1337309010).
Proof.
  rewrite <- (ADD2S 1337309010).
  rewrite (Nat.div_mod_eq 1337309012 1048576) at 1.
  rewrite D69ssaiX, M69ssaiX.
  rewrite (Nat.div_mod_eq 1337309010 1048576).
  rewrite D69ssaiY, M69ssaiY.
  rewrite <- Nat.add_assoc.
  rewrite (E69ssai).
  reflexivity.
Qed.
Lemma REP69ai : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1337309010 ++ w
  = (1, 1) :: repeat (1, 2) 1337309012 ++ w.
Proof. intro w. rewrite NUM69ssai. reflexivity. Qed.
Lemma NUM69tai1 : 761974709 = S (S (S 761974706)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tai2 : 218388371 = S 218388370.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tai3 : 761974707 = S 761974706.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E69ssajX : 218388371 = 1048576 * 208 + 284563.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT69ssajX : 284563 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D69ssajX : 218388371 / 1048576 = 208.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69ssajX E69ssajX). Qed.
Lemma M69ssajX : 218388371 mod 1048576 = 284563.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69ssajX E69ssajX). Qed.
Lemma E69ssajY : 218388369 = 1048576 * 208 + 284561.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT69ssajY : 284561 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D69ssajY : 218388369 / 1048576 = 208.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT69ssajY E69ssajY). Qed.
Lemma M69ssajY : 218388369 mod 1048576 = 284561.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT69ssajY E69ssajY). Qed.
Lemma E69ssaj : 284561 + 2 = 284563.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM69ssaj : 218388371 = S (S 218388369).
Proof.
  rewrite <- (ADD2S 218388369).
  rewrite (Nat.div_mod_eq 218388371 1048576) at 1.
  rewrite D69ssajX, M69ssajX.
  rewrite (Nat.div_mod_eq 218388369 1048576).
  rewrite D69ssajY, M69ssajY.
  rewrite <- Nat.add_assoc.
  rewrite (E69ssaj).
  reflexivity.
Qed.
Lemma REP69aj : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 218388369 ++ w
  = (1, 1) :: repeat (1, 2) 218388371 ++ w.
Proof. intro w. rewrite NUM69ssaj. reflexivity. Qed.
Lemma NUM69taj1 : 125120454 = S (S (S 125120451)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69taj2 : 12273606 = S 12273605.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69taj3 : 125120452 = S 125120451.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssak : 12273606 = S (S 12273604).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69ak : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 12273604 ++ w
  = (1, 1) :: repeat (1, 2) 12273606 ++ w.
Proof. intro w. rewrite NUM69ssak. reflexivity. Qed.
Lemma NUM69tak1 : 1641096 = S (S (S 1641093)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tak2 : 353165 = S 353164.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tak3 : 1641094 = S 1641093.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssal : 353165 = S (S 353163).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69al : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 353163 ++ w
  = (1, 1) :: repeat (1, 2) 353165 ++ w.
Proof. intro w. rewrite NUM69ssal. reflexivity. Qed.
Lemma NUM69tal1 : 198971 = S (S (S 198968)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tal2 : 25331 = S 25330.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tal3 : 198969 = S 198968.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssam : 24547216 = S (S 24547214).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69am : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 24547214 ++ w
  = (1, 1) :: repeat (1, 2) 24547216 ++ w.
Proof. intro w. rewrite NUM69ssam. reflexivity. Qed.
Lemma NUM69tam1 : 13208369 = S (S (S 13208366)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tam2 : 751477 = S 751476.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tam3 : 13208367 = S 13208366.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssan : 751477 = S (S 751475).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69an : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 751475 ++ w
  = (1, 1) :: repeat (1, 2) 751477 ++ w.
Proof. intro w. rewrite NUM69ssan. reflexivity. Qed.
Lemma NUM69tan1 : 465883 = S (S (S 465880)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tan2 : 61202 = S 61201.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tan3 : 465881 = S 465880.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssao : 1601616 = S (S 1601614).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69ao : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1601614 ++ w
  = (1, 1) :: repeat (1, 2) 1601616 ++ w.
Proof. intro w. rewrite NUM69ssao. reflexivity. Qed.
Lemma NUM69tao1 : 1027573 = S (S (S 1027570)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tao2 : 143550 = S 143549.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tao3 : 1027571 = S 1027570.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssap : 287104 = S (S 287102).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69ap : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 287102 ++ w
  = (1, 1) :: repeat (1, 2) 287104 ++ w.
Proof. intro w. rewrite NUM69ssap. reflexivity. Qed.
Lemma NUM69tap1 : 144167 = S (S (S 144164)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tap2 : 9157 = S 9156.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tap3 : 144165 = S 144164.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssaq : 3369496 = S (S 3369494).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69aq : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3369494 ++ w
  = (1, 1) :: repeat (1, 2) 3369496 ++ w.
Proof. intro w. rewrite NUM69ssaq. reflexivity. Qed.
Lemma NUM69taq1 : 2191758 = S (S (S 2191755)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69taq2 : 367928 = S 367927.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69taq3 : 2191756 = S 2191755.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69ssar : 367928 = S (S 367926).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP69ar : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 367926 ++ w
  = (1, 1) :: repeat (1, 2) 367928 ++ w.
Proof. intro w. rewrite NUM69ssar. reflexivity. Qed.
Lemma NUM69tar1 : 50702 = S (S (S 50699)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tar2 : 9618 = S 9617.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM69tar3 : 50700 = S 50699.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
