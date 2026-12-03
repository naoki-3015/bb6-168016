Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 951). *)
Lemma NUM78X2735 : 74962104 = 74962106 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
