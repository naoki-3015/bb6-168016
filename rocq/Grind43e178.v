Require Import Arith Lia.

(* NUM75X factored numeral identities (chunk 259). *)
Lemma NUM75X395 : 357664639 = 2 * 4341414 + 348981811.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
