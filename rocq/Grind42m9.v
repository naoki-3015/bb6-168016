Require Import Arith Lia.
Require Import Grind42h.
Lemma P74s7047 : 2129334311 + 2 <= 9742288130.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P74s571 : 13880556 <= 15639715.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
