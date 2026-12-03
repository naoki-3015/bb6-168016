Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 682). *)
Lemma NUM78X721 : 286475046 = 2 * 95536285 + 95402476.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
