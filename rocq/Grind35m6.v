Require Import Arith Lia.
Require Import Grind35h.
Lemma P67s3730 : 175472043 + 2 <= 299764540.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P67s2540 : 12582617 <= 16373728.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
