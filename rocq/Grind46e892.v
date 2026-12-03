Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 818). *)
Lemma NUM78X538 : 158726498 = 2 * 23884067 + 110958364.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
