Require Import Arith Lia.
Require Import Grind40h.
Lemma P72s9910 : 2934241237 <= 3006963065.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P72s1456 : 11286816 <= 16173935.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
