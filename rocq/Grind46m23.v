Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s33725 : 20142951418 + 1 <= 57312779670.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P78s5039 : 17367483 + 2 <= 26698486.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
