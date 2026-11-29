Require Import Arith Lia.

(* NUM69X factored numeral identities (chunk 173). *)
Lemma NUM69X481 : 46027031 = 2 * 4904752 + 36217527.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
