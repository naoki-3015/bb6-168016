Require Import Arith Lia.
Require Import Grind36h.
Lemma P68s3534 : 58702175 <= 65147334.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
