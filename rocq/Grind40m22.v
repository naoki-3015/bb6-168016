Require Import Arith Lia.
Require Import Grind40h.
Lemma P72s3048 : 136880926 + 2 <= 956335052.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
