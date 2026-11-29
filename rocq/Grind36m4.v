Require Import Arith Lia.
Require Import Grind36h.
Lemma P68s3547 : 428608071 + 1 <= 799795984.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P68s1540 : 13376739 <= 15280866.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
