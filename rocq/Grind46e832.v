Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 764). *)
Lemma NUM78X4486 : 211360292 = 211360294 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
