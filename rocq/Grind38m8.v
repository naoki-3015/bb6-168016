Require Import Arith Lia.
Require Import Grind38h.
Lemma P70s3212 : 590591973 <= 735811770.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
