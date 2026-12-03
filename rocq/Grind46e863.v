Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 792). *)
Lemma NUM78X2665 : 172563566 = 2 * 86281781 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
