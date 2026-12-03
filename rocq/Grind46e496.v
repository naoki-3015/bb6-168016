Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 461). *)
Lemma NUM78X2522 : 1077653774 = 1077653776 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
