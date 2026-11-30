Require Import Arith Lia.
Require Import Grind39h.
Lemma P71s745 : 39500065 + 2 <= 50714652.
Proof. cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc]. try (rewrite !Nat.tail_mul_spec). nia. Qed.
