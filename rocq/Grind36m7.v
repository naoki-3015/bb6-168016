Require Import Arith Lia.
Require Import Grind36h.
Lemma P68s29 : 194603523 <= 217482330.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
