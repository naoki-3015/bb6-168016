Require Import Arith Lia.
Require Import Grind36h.
Lemma P68s3543 : 399897990 <= 506611407.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
