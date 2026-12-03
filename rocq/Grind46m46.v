Require Import Arith Lia.
Require Import Grind46h.
Lemma P78s10055 : 33227002 + 2 <= 6003297654.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
Lemma P78u19191 : 1 <= 19137561.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
