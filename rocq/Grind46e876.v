Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 803). *)
Lemma NUM78X4500 : 169529774 = 169529776 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
