Require Import Arith Lia.
Require Import Grind40h.
Lemma P72s3053 : 2726067702 <= 3545521826.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P72s5172 : 18808839 + 2 <= 19136816.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
