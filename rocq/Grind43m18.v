Require Import Arith Lia.
Require Import Grind43h.
Lemma P75s2879 : 5818808294 <= 6370948138.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P75s11651 : 16973654 <= 18193580.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
