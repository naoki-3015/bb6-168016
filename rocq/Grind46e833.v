Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 765). *)
Lemma NUM78X4487 : 211360290 = 211360292 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
