Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 895). *)
Lemma NUM78X700 : 95536286 = S 95536285.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
