Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 749). *)
Lemma NUM78X744 : 225807550 = 2 * 112903773 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
