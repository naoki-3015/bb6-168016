Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 751). *)
Lemma NUM78X780 : 225807549 = 2 * 112903773 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
