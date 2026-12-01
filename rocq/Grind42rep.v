Require Import List Arith Lia.
Require Import Grind42h.

(* Factored list identities for the PX2A steps of           *)
(* CASCADE74 whose produced (1, 2)s merge into a spine      *)
(* repeat of length > 175000 (auto-detected by gen74.py).   *)
Lemma E74ssaX : 1808013721808 = 1048576 * 1724256 + 262352.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssaX : 262352 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssaX : 1808013721808 / 1048576 = 1724256.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssaX E74ssaX). Qed.
Lemma M74ssaX : 1808013721808 mod 1048576 = 262352.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssaX E74ssaX). Qed.
Lemma E74ssaY : 1808013721806 = 1048576 * 1724256 + 262350.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssaY : 262350 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssaY : 1808013721806 / 1048576 = 1724256.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssaY E74ssaY). Qed.
Lemma M74ssaY : 1808013721806 mod 1048576 = 262350.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssaY E74ssaY). Qed.
Lemma E74ssa : 262350 + 2 = 262352.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM74ssa : 1808013721808 = S (S 1808013721806).
Proof.
  rewrite <- (ADD2S 1808013721806).
  rewrite (Nat.div_mod_eq 1808013721808 1048576) at 1.
  rewrite D74ssaX, M74ssaX.
  rewrite (Nat.div_mod_eq 1808013721806 1048576).
  rewrite D74ssaY, M74ssaY.
  rewrite <- Nat.add_assoc.
  rewrite (E74ssa).
  reflexivity.
Qed.
Lemma REP74a : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1808013721806 ++ w
  = (1, 1) :: repeat (1, 2) 1808013721808 ++ w.
Proof. intro w. rewrite NUM74ssa. reflexivity. Qed.
Lemma NUM74ta1 : 1270499756129 = S (S (S 1270499756126)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ta2 : 314176153701 = S 314176153700.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ta3 : 1270499756127 = S 1270499756126.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E74ssbX : 314176153701 = 1048576 * 299621 + 764005.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssbX : 764005 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssbX : 314176153701 / 1048576 = 299621.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssbX E74ssbX). Qed.
Lemma M74ssbX : 314176153701 mod 1048576 = 764005.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssbX E74ssbX). Qed.
Lemma E74ssbY : 314176153699 = 1048576 * 299621 + 764003.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssbY : 764003 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssbY : 314176153699 / 1048576 = 299621.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssbY E74ssbY). Qed.
Lemma M74ssbY : 314176153699 mod 1048576 = 764003.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssbY E74ssbY). Qed.
Lemma E74ssb : 764003 + 2 = 764005.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM74ssb : 314176153701 = S (S 314176153699).
Proof.
  rewrite <- (ADD2S 314176153699).
  rewrite (Nat.div_mod_eq 314176153701 1048576) at 1.
  rewrite D74ssbX, M74ssbX.
  rewrite (Nat.div_mod_eq 314176153699 1048576).
  rewrite D74ssbY, M74ssbY.
  rewrite <- Nat.add_assoc.
  rewrite (E74ssb).
  reflexivity.
Qed.
Lemma REP74b : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 314176153699 ++ w
  = (1, 1) :: repeat (1, 2) 314176153701 ++ w.
Proof. intro w. rewrite NUM74ssb. reflexivity. Qed.
Lemma NUM74tb1 : 157288989893 = S (S (S 157288989890)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tb2 : 5868482479 = S 5868482478.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tb3 : 157288989891 = S 157288989890.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E74sscX : 5868482479 = 1048576 * 5596 + 651183.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74sscX : 651183 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74sscX : 5868482479 / 1048576 = 5596.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74sscX E74sscX). Qed.
Lemma M74sscX : 5868482479 mod 1048576 = 651183.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74sscX E74sscX). Qed.
Lemma E74sscY : 5868482477 = 1048576 * 5596 + 651181.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74sscY : 651181 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74sscY : 5868482477 / 1048576 = 5596.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74sscY E74sscY). Qed.
Lemma M74sscY : 5868482477 mod 1048576 = 651181.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74sscY E74sscY). Qed.
Lemma E74ssc : 651181 + 2 = 651183.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM74ssc : 5868482479 = S (S 5868482477).
Proof.
  rewrite <- (ADD2S 5868482477).
  rewrite (Nat.div_mod_eq 5868482479 1048576) at 1.
  rewrite D74sscX, M74sscX.
  rewrite (Nat.div_mod_eq 5868482477 1048576).
  rewrite D74sscY, M74sscY.
  rewrite <- Nat.add_assoc.
  rewrite (E74ssc).
  reflexivity.
Qed.
Lemma REP74c : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 5868482477 ++ w
  = (1, 1) :: repeat (1, 2) 5868482479 ++ w.
Proof. intro w. rewrite NUM74ssc. reflexivity. Qed.
Lemma NUM74tc1 : 3006963066 = S (S (S 3006963063)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tc2 : 245140838 = S 245140837.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tc3 : 3006963064 = S 3006963063.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E74ssdX : 245140838 = 1048576 * 233 + 822630.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssdX : 822630 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssdX : 245140838 / 1048576 = 233.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssdX E74ssdX). Qed.
Lemma M74ssdX : 245140838 mod 1048576 = 822630.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssdX E74ssdX). Qed.
Lemma E74ssdY : 245140836 = 1048576 * 233 + 822628.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssdY : 822628 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssdY : 245140836 / 1048576 = 233.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssdY E74ssdY). Qed.
Lemma M74ssdY : 245140836 mod 1048576 = 822628.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssdY E74ssdY). Qed.
Lemma E74ssd : 822628 + 2 = 822630.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM74ssd : 245140838 = S (S 245140836).
Proof.
  rewrite <- (ADD2S 245140836).
  rewrite (Nat.div_mod_eq 245140838 1048576) at 1.
  rewrite D74ssdX, M74ssdX.
  rewrite (Nat.div_mod_eq 245140836 1048576).
  rewrite D74ssdY, M74ssdY.
  rewrite <- Nat.add_assoc.
  rewrite (E74ssd).
  reflexivity.
Qed.
Lemma REP74d : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 245140836 ++ w
  = (1, 1) :: repeat (1, 2) 245140838 ++ w.
Proof. intro w. rewrite NUM74ssd. reflexivity. Qed.
Lemma NUM74td1 : 31687688 = S (S (S 31687685)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74td2 : 13880557 = S 13880556.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74td3 : 31687686 = S 31687685.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74sse : 13880557 = S (S 13880555).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74e : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 13880555 ++ w
  = (1, 1) :: repeat (1, 2) 13880557 ++ w.
Proof. intro w. rewrite NUM74sse. reflexivity. Qed.
Lemma NUM74te1 : 8471662 = S (S (S 8471659)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74te2 : 1060669 = S 1060668.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74te3 : 8471660 = S 8471659.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssf : 1060669 = S (S 1060667).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74f : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1060667 ++ w
  = (1, 1) :: repeat (1, 2) 1060669 ++ w.
Proof. intro w. rewrite NUM74ssf. reflexivity. Qed.
Lemma NUM74tf1 : 174239 = S (S (S 174236)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tf2 : 104511 = S 104510.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tf3 : 174237 = S 174236.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssg : 2295580 = S (S 2295578).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74g : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2295578 ++ w
  = (1, 1) :: repeat (1, 2) 2295580 ++ w.
Proof. intro w. rewrite NUM74ssg. reflexivity. Qed.
Lemma NUM74tg1 : 1165180 = S (S (S 1165177)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tg2 : 17481 = S 17480.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tg3 : 1165178 = S 1165177.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E74sshX : 490281680 = 1048576 * 467 + 596688.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74sshX : 596688 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74sshX : 490281680 / 1048576 = 467.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74sshX E74sshX). Qed.
Lemma M74sshX : 490281680 mod 1048576 = 596688.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74sshX E74sshX). Qed.
Lemma E74sshY : 490281678 = 1048576 * 467 + 596686.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74sshY : 596686 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74sshY : 490281678 / 1048576 = 467.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74sshY E74sshY). Qed.
Lemma M74sshY : 490281678 mod 1048576 = 596686.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74sshY E74sshY). Qed.
Lemma E74ssh : 596686 + 2 = 596688.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM74ssh : 490281680 = S (S 490281678).
Proof.
  rewrite <- (ADD2S 490281678).
  rewrite (Nat.div_mod_eq 490281680 1048576) at 1.
  rewrite D74sshX, M74sshX.
  rewrite (Nat.div_mod_eq 490281678 1048576).
  rewrite D74sshY, M74sshY.
  rewrite <- Nat.add_assoc.
  rewrite (E74ssh).
  reflexivity.
Qed.
Lemma REP74h : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 490281678 ++ w
  = (1, 1) :: repeat (1, 2) 490281680 ++ w.
Proof. intro w. rewrite NUM74ssh. reflexivity. Qed.
Lemma NUM74th1 : 249067409 = S (S (S 249067406)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74th2 : 27761117 = S 27761116.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74th3 : 249067407 = S 249067406.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssi : 27761117 = S (S 27761115).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74i : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 27761115 ++ w
  = (1, 1) :: repeat (1, 2) 27761117 ++ w.
Proof. intro w. rewrite NUM74ssi. reflexivity. Qed.
Lemma NUM74ti1 : 15639716 = S (S (S 15639713)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ti2 : 4591163 = S 4591162.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ti3 : 15639714 = S 15639713.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssj : 4591163 = S (S 4591161).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74j : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4591161 ++ w
  = (1, 1) :: repeat (1, 2) 4591163 ++ w.
Proof. intro w. rewrite NUM74ssj. reflexivity. Qed.
Lemma NUM74tj1 : 2897313 = S (S (S 2897310)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tj2 : 318675 = S 318674.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tj3 : 2897311 = S 2897310.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssk : 318675 = S (S 318673).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74k : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 318673 ++ w
  = (1, 1) :: repeat (1, 2) 318675 ++ w.
Proof. intro w. rewrite NUM74ssk. reflexivity. Qed.
Lemma NUM74tk1 : 222691 = S (S (S 222688)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tk2 : 35425 = S 35424.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tk3 : 222689 = S 222688.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssl : 647482 = S (S 647480).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74l : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 647480 ++ w
  = (1, 1) :: repeat (1, 2) 647482 ++ w.
Proof. intro w. rewrite NUM74ssl. reflexivity. Qed.
Lemma NUM74tl1 : 460387 = S (S (S 460384)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tl2 : 89197 = S 89196.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tl3 : 460385 = S 460384.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E74ssmX : 55522238 = 1048576 * 52 + 996286.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssmX : 996286 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssmX : 55522238 / 1048576 = 52.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssmX E74ssmX). Qed.
Lemma M74ssmX : 55522238 mod 1048576 = 996286.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssmX E74ssmX). Qed.
Lemma E74ssmY : 55522236 = 1048576 * 52 + 996284.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssmY : 996284 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssmY : 55522236 / 1048576 = 52.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssmY E74ssmY). Qed.
Lemma M74ssmY : 55522236 mod 1048576 = 996284.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssmY E74ssmY). Qed.
Lemma E74ssm : 996284 + 2 = 996286.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM74ssm : 55522238 = S (S 55522236).
Proof.
  rewrite <- (ADD2S 55522236).
  rewrite (Nat.div_mod_eq 55522238 1048576) at 1.
  rewrite D74ssmX, M74ssmX.
  rewrite (Nat.div_mod_eq 55522236 1048576).
  rewrite D74ssmY, M74ssmY.
  rewrite <- Nat.add_assoc.
  rewrite (E74ssm).
  reflexivity.
Qed.
Lemma REP74m : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 55522236 ++ w
  = (1, 1) :: repeat (1, 2) 55522238 ++ w.
Proof. intro w. rewrite NUM74ssm. reflexivity. Qed.
Lemma NUM74tm1 : 34218504 = S (S (S 34218501)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tm2 : 10147323 = S 10147322.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tm3 : 34218502 = S 34218501.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssn : 10147323 = S (S 10147321).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74n : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 10147321 ++ w
  = (1, 1) :: repeat (1, 2) 10147323 ++ w.
Proof. intro w. rewrite NUM74ssn. reflexivity. Qed.
Lemma NUM74tn1 : 6168121 = S (S (S 6168118)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tn2 : 845788 = S 845787.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tn3 : 6168119 = S 6168118.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74sso : 845788 = S (S 845786).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74o : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 845786 ++ w
  = (1, 1) :: repeat (1, 2) 845788 ++ w.
Proof. intro w. rewrite NUM74sso. reflexivity. Qed.
Lemma NUM74to1 : 99411 = S (S (S 99408)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74to2 : 4223 = S 4222.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74to3 : 99409 = S 99408.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssp : 1719854 = S (S 1719852).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74p : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1719852 ++ w
  = (1, 1) :: repeat (1, 2) 1719854 ++ w.
Proof. intro w. rewrite NUM74ssp. reflexivity. Qed.
Lemma NUM74tp1 : 890076 = S (S (S 890073)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tp2 : 27165 = S 27164.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tp3 : 890074 = S 890073.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E74ssqX : 11736964962 = 1048576 * 11193 + 253794.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssqX : 253794 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssqX : 11736964962 / 1048576 = 11193.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssqX E74ssqX). Qed.
Lemma M74ssqX : 11736964962 mod 1048576 = 253794.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssqX E74ssqX). Qed.
Lemma E74ssqY : 11736964960 = 1048576 * 11193 + 253792.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssqY : 253792 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssqY : 11736964960 / 1048576 = 11193.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssqY E74ssqY). Qed.
Lemma M74ssqY : 11736964960 mod 1048576 = 253792.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssqY E74ssqY). Qed.
Lemma E74ssq : 253792 + 2 = 253794.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM74ssq : 11736964962 = S (S 11736964960).
Proof.
  rewrite <- (ADD2S 11736964960).
  rewrite (Nat.div_mod_eq 11736964962 1048576) at 1.
  rewrite D74ssqX, M74ssqX.
  rewrite (Nat.div_mod_eq 11736964960 1048576).
  rewrite D74ssqY, M74ssqY.
  rewrite <- Nat.add_assoc.
  rewrite (E74ssq).
  reflexivity.
Qed.
Lemma REP74q : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 11736964960 ++ w
  = (1, 1) :: repeat (1, 2) 11736964962 ++ w.
Proof. intro w. rewrite NUM74ssq. reflexivity. Qed.
Lemma NUM74tq1 : 7404600504 = S (S (S 7404600501)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tq2 : 1063064057 = S 1063064056.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tq3 : 7404600502 = S 7404600501.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E74ssrX : 1063064057 = 1048576 * 1013 + 856569.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssrX : 856569 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssrX : 1063064057 / 1048576 = 1013.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssrX E74ssrX). Qed.
Lemma M74ssrX : 1063064057 mod 1048576 = 856569.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssrX E74ssrX). Qed.
Lemma E74ssrY : 1063064055 = 1048576 * 1013 + 856567.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssrY : 856567 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssrY : 1063064055 / 1048576 = 1013.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssrY E74ssrY). Qed.
Lemma M74ssrY : 1063064055 mod 1048576 = 856567.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssrY E74ssrY). Qed.
Lemma E74ssr : 856567 + 2 = 856569.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM74ssr : 1063064057 = S (S 1063064055).
Proof.
  rewrite <- (ADD2S 1063064055).
  rewrite (Nat.div_mod_eq 1063064057 1048576) at 1.
  rewrite D74ssrX, M74ssrX.
  rewrite (Nat.div_mod_eq 1063064055 1048576).
  rewrite D74ssrY, M74ssrY.
  rewrite <- Nat.add_assoc.
  rewrite (E74ssr).
  reflexivity.
Qed.
Lemma REP74r : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1063064055 ++ w
  = (1, 1) :: repeat (1, 2) 1063064057 ++ w.
Proof. intro w. rewrite NUM74ssr. reflexivity. Qed.
Lemma NUM74tr1 : 601326160 = S (S (S 601326157)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tr2 : 69446093 = S 69446092.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tr3 : 601326158 = S 601326157.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E74sssX : 69446093 = 1048576 * 66 + 240077.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74sssX : 240077 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74sssX : 69446093 / 1048576 = 66.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74sssX E74sssX). Qed.
Lemma M74sssX : 69446093 mod 1048576 = 240077.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74sssX E74sssX). Qed.
Lemma E74sssY : 69446091 = 1048576 * 66 + 240075.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74sssY : 240075 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74sssY : 69446091 / 1048576 = 66.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74sssY E74sssY). Qed.
Lemma M74sssY : 69446091 mod 1048576 = 240075.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74sssY E74sssY). Qed.
Lemma E74sss : 240075 + 2 = 240077.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM74sss : 69446093 = S (S 69446091).
Proof.
  rewrite <- (ADD2S 69446091).
  rewrite (Nat.div_mod_eq 69446093 1048576) at 1.
  rewrite D74sssX, M74sssX.
  rewrite (Nat.div_mod_eq 69446091 1048576).
  rewrite D74sssY, M74sssY.
  rewrite <- Nat.add_assoc.
  rewrite (E74sss).
  reflexivity.
Qed.
Lemma REP74s : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 69446091 ++ w
  = (1, 1) :: repeat (1, 2) 69446093 ++ w.
Proof. intro w. rewrite NUM74sss. reflexivity. Qed.
Lemma NUM74ts1 : 21331481 = S (S (S 21331478)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ts2 : 13587035 = S 13587034.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ts3 : 21331479 = S 21331478.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E74sstX : 160223670 = 1048576 * 152 + 840118.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74sstX : 840118 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74sstX : 160223670 / 1048576 = 152.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74sstX E74sstX). Qed.
Lemma M74sstX : 160223670 mod 1048576 = 840118.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74sstX E74sstX). Qed.
Lemma E74sstY : 160223668 = 1048576 * 152 + 840116.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74sstY : 840116 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74sstY : 160223668 / 1048576 = 152.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74sstY E74sstY). Qed.
Lemma M74sstY : 160223668 mod 1048576 = 840116.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74sstY E74sstY). Qed.
Lemma E74sst : 840116 + 2 = 840118.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM74sst : 160223670 = S (S 160223668).
Proof.
  rewrite <- (ADD2S 160223668).
  rewrite (Nat.div_mod_eq 160223670 1048576) at 1.
  rewrite D74sstX, M74sstX.
  rewrite (Nat.div_mod_eq 160223668 1048576).
  rewrite D74sstY, M74sstY.
  rewrite <- Nat.add_assoc.
  rewrite (E74sst).
  reflexivity.
Qed.
Lemma REP74t : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 160223668 ++ w
  = (1, 1) :: repeat (1, 2) 160223670 ++ w.
Proof. intro w. rewrite NUM74sst. reflexivity. Qed.
Lemma NUM74tt1 : 83033128 = S (S (S 83033125)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tt2 : 2179317 = S 2179316.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tt3 : 83033126 = S 83033125.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssu : 2179317 = S (S 2179315).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74u : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2179315 ++ w
  = (1, 1) :: repeat (1, 2) 2179317 ++ w.
Proof. intro w. rewrite NUM74ssu. reflexivity. Qed.
Lemma NUM74tu1 : 258475 = S (S (S 258472)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tu2 : 159855 = S 159854.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tu3 : 258473 = S 258472.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssv : 4617112 = S (S 4617110).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74v : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4617110 ++ w
  = (1, 1) :: repeat (1, 2) 4617112 ++ w.
Proof. intro w. rewrite NUM74ssv. reflexivity. Qed.
Lemma NUM74tv1 : 2339172 = S (S (S 2339169)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tv2 : 26507 = S 26506.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tv3 : 2339170 = S 2339169.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssw : 259972 = S (S 259970).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74w : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 259970 ++ w
  = (1, 1) :: repeat (1, 2) 259972 ++ w.
Proof. intro w. rewrite NUM74ssw. reflexivity. Qed.
Lemma NUM74tw1 : 148829 = S (S (S 148826)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tw2 : 42895 = S 42894.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tw3 : 148827 = S 148826.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssx : 582984 = S (S 582982).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74x : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 582982 ++ w
  = (1, 1) :: repeat (1, 2) 582984 ++ w.
Proof. intro w. rewrite NUM74ssx. reflexivity. Qed.
Lemma NUM74tx1 : 345766 = S (S (S 345763)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tx2 : 51224 = S 51223.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tx3 : 345764 = S 345763.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssy : 9234228 = S (S 9234226).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74y : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 9234226 ++ w
  = (1, 1) :: repeat (1, 2) 9234228 ++ w.
Proof. intro w. rewrite NUM74ssy. reflexivity. Qed.
Lemma NUM74ty1 : 4836139 = S (S (S 4836136)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ty2 : 1165971 = S 1165970.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ty3 : 4836137 = S 4836136.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssz : 1165971 = S (S 1165969).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74z : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1165969 ++ w
  = (1, 1) :: repeat (1, 2) 1165971 ++ w.
Proof. intro w. rewrite NUM74ssz. reflexivity. Qed.
Lemma NUM74tz1 : 597645 = S (S (S 597642)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tz2 : 236393 = S 236392.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tz3 : 597643 = S 597642.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssaa : 236393 = S (S 236391).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74aa : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 236391 ++ w
  = (1, 1) :: repeat (1, 2) 236393 ++ w.
Proof. intro w. rewrite NUM74ssaa. reflexivity. Qed.
Lemma NUM74taa1 : 142406 = S (S (S 142403)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74taa2 : 19439 = S 19438.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74taa3 : 142404 = S 142403.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssab : 20972654 = S (S 20972652).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74ab : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 20972652 ++ w
  = (1, 1) :: repeat (1, 2) 20972654 ++ w.
Proof. intro w. rewrite NUM74ssab. reflexivity. Qed.
Lemma NUM74tab1 : 11691030 = S (S (S 11691027)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tab2 : 1638761 = S 1638760.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tab3 : 11691028 = S 11691027.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssac : 1638761 = S (S 1638759).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74ac : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1638759 ++ w
  = (1, 1) :: repeat (1, 2) 1638761 ++ w.
Proof. intro w. rewrite NUM74ssac. reflexivity. Qed.
Lemma NUM74tac1 : 255500 = S (S (S 255497)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tac2 : 84419 = S 84418.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tac3 : 255498 = S 255497.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssad : 3277526 = S (S 3277524).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74ad : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3277524 ++ w
  = (1, 1) :: repeat (1, 2) 3277526 ++ w.
Proof. intro w. rewrite NUM74ssad. reflexivity. Qed.
Lemma NUM74tad1 : 1725420 = S (S (S 1725417)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tad2 : 200591 = S 200590.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tad3 : 1725418 = S 1725417.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssae : 200591 = S (S 200589).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74ae : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 200589 ++ w
  = (1, 1) :: repeat (1, 2) 200591 ++ w.
Proof. intro w. rewrite NUM74ssae. reflexivity. Qed.
Lemma NUM74tae1 : 103901 = S (S (S 103898)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tae2 : 10497 = S 10496.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tae3 : 103899 = S 103898.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssaf : 442092 = S (S 442090).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74af : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 442090 ++ w
  = (1, 1) :: repeat (1, 2) 442092 ++ w.
Proof. intro w. rewrite NUM74ssaf. reflexivity. Qed.
Lemma NUM74taf1 : 242591 = S (S (S 242588)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74taf2 : 26673 = S 26672.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74taf3 : 242589 = S 242588.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E74ssagX : 2126128118 = 1048576 * 2027 + 664566.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssagX : 664566 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssagX : 2126128118 / 1048576 = 2027.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssagX E74ssagX). Qed.
Lemma M74ssagX : 2126128118 mod 1048576 = 664566.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssagX E74ssagX). Qed.
Lemma E74ssagY : 2126128116 = 1048576 * 2027 + 664564.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssagY : 664564 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssagY : 2126128116 / 1048576 = 2027.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssagY E74ssagY). Qed.
Lemma M74ssagY : 2126128116 mod 1048576 = 664564.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssagY E74ssagY). Qed.
Lemma E74ssag : 664564 + 2 = 664566.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM74ssag : 2126128118 = S (S 2126128116).
Proof.
  rewrite <- (ADD2S 2126128116).
  rewrite (Nat.div_mod_eq 2126128118 1048576) at 1.
  rewrite D74ssagX, M74ssagX.
  rewrite (Nat.div_mod_eq 2126128116 1048576).
  rewrite D74ssagY, M74ssagY.
  rewrite <- Nat.add_assoc.
  rewrite (E74ssag).
  reflexivity.
Qed.
Lemma REP74ag : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2126128116 ++ w
  = (1, 1) :: repeat (1, 2) 2126128118 ++ w.
Proof. intro w. rewrite NUM74ssag. reflexivity. Qed.
Lemma NUM74tag1 : 1205050686 = S (S (S 1205050683)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tag2 : 320447343 = S 320447342.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tag3 : 1205050684 = S 1205050683.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E74ssahX : 320447343 = 1048576 * 305 + 631663.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssahX : 631663 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssahX : 320447343 / 1048576 = 305.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssahX E74ssahX). Qed.
Lemma M74ssahX : 320447343 mod 1048576 = 631663.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssahX E74ssahX). Qed.
Lemma E74ssahY : 320447341 = 1048576 * 305 + 631661.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssahY : 631661 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssahY : 320447341 / 1048576 = 305.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssahY E74ssahY). Qed.
Lemma M74ssahY : 320447341 mod 1048576 = 631661.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssahY E74ssahY). Qed.
Lemma E74ssah : 631661 + 2 = 631663.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM74ssah : 320447343 = S (S 320447341).
Proof.
  rewrite <- (ADD2S 320447341).
  rewrite (Nat.div_mod_eq 320447343 1048576) at 1.
  rewrite D74ssahX, M74ssahX.
  rewrite (Nat.div_mod_eq 320447341 1048576).
  rewrite D74ssahY, M74ssahY.
  rewrite <- Nat.add_assoc.
  rewrite (E74ssah).
  reflexivity.
Qed.
Lemma REP74ah : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 320447341 ++ w
  = (1, 1) :: repeat (1, 2) 320447343 ++ w.
Proof. intro w. rewrite NUM74ssah. reflexivity. Qed.
Lemma NUM74tah1 : 169250167 = S (S (S 169250164)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tah2 : 41945311 = S 41945310.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tah3 : 169250165 = S 169250164.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E74ssaiX : 41945311 = 1048576 * 40 + 2271.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssaiX : 2271 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssaiX : 41945311 / 1048576 = 40.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssaiX E74ssaiX). Qed.
Lemma M74ssaiX : 41945311 mod 1048576 = 2271.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssaiX E74ssaiX). Qed.
Lemma E74ssaiY : 41945309 = 1048576 * 40 + 2269.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssaiY : 2269 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssaiY : 41945309 / 1048576 = 40.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssaiY E74ssaiY). Qed.
Lemma M74ssaiY : 41945309 mod 1048576 = 2269.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssaiY E74ssaiY). Qed.
Lemma E74ssai : 2269 + 2 = 2271.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM74ssai : 41945311 = S (S 41945309).
Proof.
  rewrite <- (ADD2S 41945309).
  rewrite (Nat.div_mod_eq 41945311 1048576) at 1.
  rewrite D74ssaiX, M74ssaiX.
  rewrite (Nat.div_mod_eq 41945309 1048576).
  rewrite D74ssaiY, M74ssaiY.
  rewrite <- Nat.add_assoc.
  rewrite (E74ssai).
  reflexivity.
Qed.
Lemma REP74ai : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 41945309 ++ w
  = (1, 1) :: repeat (1, 2) 41945311 ++ w.
Proof. intro w. rewrite NUM74ssai. reflexivity. Qed.
Lemma NUM74tai1 : 22831105 = S (S (S 22831102)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tai2 : 6555055 = S 6555054.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tai3 : 22831103 = S 22831102.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssaj : 6555055 = S (S 6555053).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74aj : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 6555053 ++ w
  = (1, 1) :: repeat (1, 2) 6555055 ++ w.
Proof. intro w. rewrite NUM74ssaj. reflexivity. Qed.
Lemma NUM74taj1 : 3717575 = S (S (S 3717572)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74taj2 : 959867 = S 959866.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74taj3 : 3717573 = S 3717572.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssak : 959867 = S (S 959865).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74ak : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 959865 ++ w
  = (1, 1) :: repeat (1, 2) 959867 ++ w.
Proof. intro w. rewrite NUM74ssak. reflexivity. Qed.
Lemma NUM74tak1 : 555656 = S (S (S 555653)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tak2 : 66917 = S 66916.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tak3 : 555654 = S 555653.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E74ssalX : 23473929928 = 1048576 * 22386 + 507592.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssalX : 507592 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssalX : 23473929928 / 1048576 = 22386.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssalX E74ssalX). Qed.
Lemma M74ssalX : 23473929928 mod 1048576 = 507592.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssalX E74ssalX). Qed.
Lemma E74ssalY : 23473929926 = 1048576 * 22386 + 507590.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssalY : 507590 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssalY : 23473929926 / 1048576 = 22386.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssalY E74ssalY). Qed.
Lemma M74ssalY : 23473929926 mod 1048576 = 507590.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssalY E74ssalY). Qed.
Lemma E74ssal : 507590 + 2 = 507592.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM74ssal : 23473929928 = S (S 23473929926).
Proof.
  rewrite <- (ADD2S 23473929926).
  rewrite (Nat.div_mod_eq 23473929928 1048576) at 1.
  rewrite D74ssalX, M74ssalX.
  rewrite (Nat.div_mod_eq 23473929926 1048576).
  rewrite D74ssalY, M74ssalY.
  rewrite <- Nat.add_assoc.
  rewrite (E74ssal).
  reflexivity.
Qed.
Lemma REP74al : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 23473929926 ++ w
  = (1, 1) :: repeat (1, 2) 23473929928 ++ w.
Proof. intro w. rewrite NUM74ssal. reflexivity. Qed.
Lemma NUM74tal1 : 12763181111 = S (S (S 12763181108)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tal2 : 4252256239 = S 4252256238.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tal3 : 12763181109 = S 12763181108.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E74ssamX : 4252256239 = 1048576 * 4055 + 280559.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssamX : 280559 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssamX : 4252256239 / 1048576 = 4055.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssamX E74ssamX). Qed.
Lemma M74ssamX : 4252256239 mod 1048576 = 280559.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssamX E74ssamX). Qed.
Lemma E74ssamY : 4252256237 = 1048576 * 4055 + 280557.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssamY : 280557 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssamY : 4252256237 / 1048576 = 4055.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssamY E74ssamY). Qed.
Lemma M74ssamY : 4252256237 mod 1048576 = 280557.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssamY E74ssamY). Qed.
Lemma E74ssam : 280557 + 2 = 280559.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM74ssam : 4252256239 = S (S 4252256237).
Proof.
  rewrite <- (ADD2S 4252256237).
  rewrite (Nat.div_mod_eq 4252256239 1048576) at 1.
  rewrite D74ssamX, M74ssamX.
  rewrite (Nat.div_mod_eq 4252256237 1048576).
  rewrite D74ssamY, M74ssamY.
  rewrite <- Nat.add_assoc.
  rewrite (E74ssam).
  reflexivity.
Qed.
Lemma REP74am : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 4252256237 ++ w
  = (1, 1) :: repeat (1, 2) 4252256239 ++ w.
Proof. intro w. rewrite NUM74ssam. reflexivity. Qed.
Lemma NUM74tam1 : 2690284115 = S (S (S 2690284112)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tam2 : 726254231 = S 726254230.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tam3 : 2690284113 = S 2690284112.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E74ssanX : 726254231 = 1048576 * 692 + 639639.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssanX : 639639 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssanX : 726254231 / 1048576 = 692.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssanX E74ssanX). Qed.
Lemma M74ssanX : 726254231 mod 1048576 = 639639.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssanX E74ssanX). Qed.
Lemma E74ssanY : 726254229 = 1048576 * 692 + 639637.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssanY : 639637 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssanY : 726254229 / 1048576 = 692.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssanY E74ssanY). Qed.
Lemma M74ssanY : 726254229 mod 1048576 = 639637.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssanY E74ssanY). Qed.
Lemma E74ssan : 639637 + 2 = 639639.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM74ssan : 726254231 = S (S 726254229).
Proof.
  rewrite <- (ADD2S 726254229).
  rewrite (Nat.div_mod_eq 726254231 1048576) at 1.
  rewrite D74ssanX, M74ssanX.
  rewrite (Nat.div_mod_eq 726254229 1048576).
  rewrite D74ssanY, M74ssanY.
  rewrite <- Nat.add_assoc.
  rewrite (E74ssan).
  reflexivity.
Qed.
Lemma REP74an : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 726254229 ++ w
  = (1, 1) :: repeat (1, 2) 726254231 ++ w.
Proof. intro w. rewrite NUM74ssan. reflexivity. Qed.
Lemma NUM74tan1 : 414058961 = S (S (S 414058958)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tan2 : 56853263 = S 56853262.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tan3 : 414058959 = S 414058958.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E74ssaoX : 56853263 = 1048576 * 54 + 230159.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssaoX : 230159 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssaoX : 56853263 / 1048576 = 54.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssaoX E74ssaoX). Qed.
Lemma M74ssaoX : 56853263 mod 1048576 = 230159.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssaoX E74ssaoX). Qed.
Lemma E74ssaoY : 56853261 = 1048576 * 54 + 230157.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssaoY : 230157 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssaoY : 56853261 / 1048576 = 54.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssaoY E74ssaoY). Qed.
Lemma M74ssaoY : 56853261 mod 1048576 = 230157.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssaoY E74ssaoY). Qed.
Lemma E74ssao : 230157 + 2 = 230159.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM74ssao : 56853263 = S (S 56853261).
Proof.
  rewrite <- (ADD2S 56853261).
  rewrite (Nat.div_mod_eq 56853263 1048576) at 1.
  rewrite D74ssaoX, M74ssaoX.
  rewrite (Nat.div_mod_eq 56853261 1048576).
  rewrite D74ssaoY, M74ssaoY.
  rewrite <- Nat.add_assoc.
  rewrite (E74ssao).
  reflexivity.
Qed.
Lemma REP74ao : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 56853261 ++ w
  = (1, 1) :: repeat (1, 2) 56853263 ++ w.
Proof. intro w. rewrite NUM74ssao. reflexivity. Qed.
Lemma NUM74tao1 : 8474793 = S (S (S 8474790)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tao2 : 1089104 = S 1089103.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tao3 : 8474791 = S 8474790.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssap : 1089104 = S (S 1089102).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74ap : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1089102 ++ w
  = (1, 1) :: repeat (1, 2) 1089104 ++ w.
Proof. intro w. rewrite NUM74ssap. reflexivity. Qed.
Lemma NUM74tap1 : 312263 = S (S (S 312260)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tap2 : 176890 = S 176889.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tap3 : 312261 = S 312260.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssaq : 2490474 = S (S 2490472).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74aq : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 2490472 ++ w
  = (1, 1) :: repeat (1, 2) 2490474 ++ w.
Proof. intro w. rewrite NUM74ssaq. reflexivity. Qed.
Lemma NUM74taq1 : 1265994 = S (S (S 1265991)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74taq2 : 19562 = S 19561.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74taq3 : 1265992 = S 1265991.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma E74ssarX : 115022162 = 1048576 * 109 + 727378.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssarX : 727378 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssarX : 115022162 / 1048576 = 109.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssarX E74ssarX). Qed.
Lemma M74ssarX : 115022162 mod 1048576 = 727378.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssarX E74ssarX). Qed.
Lemma E74ssarY : 115022160 = 1048576 * 109 + 727376.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma HLT74ssarY : 727376 < 1048576.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma D74ssarY : 115022160 / 1048576 = 109.
Proof. symmetry. exact (Nat.div_unique _ _ _ _ HLT74ssarY E74ssarY). Qed.
Lemma M74ssarY : 115022160 mod 1048576 = 727376.
Proof. symmetry. exact (Nat.mod_unique _ _ _ _ HLT74ssarY E74ssarY). Qed.
Lemma E74ssar : 727376 + 2 = 727378.
Proof. apply Nat.eqb_eq; vm_compute; reflexivity. Qed.
Lemma NUM74ssar : 115022162 = S (S 115022160).
Proof.
  rewrite <- (ADD2S 115022160).
  rewrite (Nat.div_mod_eq 115022162 1048576) at 1.
  rewrite D74ssarX, M74ssarX.
  rewrite (Nat.div_mod_eq 115022160 1048576).
  rewrite D74ssarY, M74ssarY.
  rewrite <- Nat.add_assoc.
  rewrite (E74ssar).
  reflexivity.
Qed.
Lemma REP74ar : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 115022160 ++ w
  = (1, 1) :: repeat (1, 2) 115022162 ++ w.
Proof. intro w. rewrite NUM74ssar. reflexivity. Qed.
Lemma NUM74tar1 : 61834215 = S (S (S 61834212)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tar2 : 3127511 = S 3127510.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tar3 : 61834213 = S 61834212.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssas : 3127511 = S (S 3127509).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74as : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 3127509 ++ w
  = (1, 1) :: repeat (1, 2) 3127511 ++ w.
Proof. intro w. rewrite NUM74ssas. reflexivity. Qed.
Lemma NUM74tas1 : 377691 = S (S (S 377688)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tas2 : 227042 = S 227041.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tas3 : 377689 = S 377688.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssat : 6632716 = S (S 6632714).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74at : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 6632714 ++ w
  = (1, 1) :: repeat (1, 2) 6632716 ++ w.
Proof. intro w. rewrite NUM74ssat. reflexivity. Qed.
Lemma NUM74tat1 : 3354553 = S (S (S 3354550)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tat2 : 30550 = S 30549.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tat3 : 3354551 = S 3354550.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssau : 295352 = S (S 295350).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74au : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 295350 ++ w
  = (1, 1) :: repeat (1, 2) 295352 ++ w.
Proof. intro w. rewrite NUM74ssau. reflexivity. Qed.
Lemma NUM74tau1 : 171585 = S (S (S 171582)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tau2 : 49335 = S 49334.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tau3 : 171583 = S 171582.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssav : 663620 = S (S 663618).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74av : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 663618 ++ w
  = (1, 1) :: repeat (1, 2) 663620 ++ w.
Proof. intro w. rewrite NUM74ssav. reflexivity. Qed.
Lemma NUM74tav1 : 394026 = S (S (S 394023)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tav2 : 58732 = S 58731.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tav3 : 394024 = S 394023.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssaw : 14203614 = S (S 14203612).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74aw : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 14203612 ++ w
  = (1, 1) :: repeat (1, 2) 14203614 ++ w.
Proof. intro w. rewrite NUM74ssaw. reflexivity. Qed.
Lemma NUM74taw1 : 7959960 = S (S (S 7959957)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74taw2 : 680449 = S 680448.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74taw3 : 7959958 = S 7959957.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssax : 680449 = S (S 680447).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74ax : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 680447 ++ w
  = (1, 1) :: repeat (1, 2) 680449 ++ w.
Proof. intro w. rewrite NUM74ssax. reflexivity. Qed.
Lemma NUM74tax1 : 259731 = S (S (S 259728)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tax2 : 163003 = S 163002.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tax3 : 259729 = S 259728.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssay : 1620632 = S (S 1620630).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74ay : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 1620630 ++ w
  = (1, 1) :: repeat (1, 2) 1620632 ++ w.
Proof. intro w. rewrite NUM74ssay. reflexivity. Qed.
Lemma NUM74tay1 : 843452 = S (S (S 843449)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tay2 : 19381 = S 19380.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74tay3 : 843450 = S 843449.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74ssaz : 191480 = S (S 191478).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma REP74az : forall w,
  (1, 1) :: (1, 2) :: (1, 2) :: repeat (1, 2) 191478 ++ w
  = (1, 1) :: repeat (1, 2) 191480 ++ w.
Proof. intro w. rewrite NUM74ssaz. reflexivity. Qed.
Lemma NUM74taz1 : 100624 = S (S (S 100621)).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74taz2 : 12381 = S 12380.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
Lemma NUM74taz3 : 100622 = S 100621.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
