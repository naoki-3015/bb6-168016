Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 802). *)
Lemma NUM78X4499 : 169529776 = 169529778 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
