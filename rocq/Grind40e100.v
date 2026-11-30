Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 189). *)
Lemma NUM72X704 : 194488184 = 194488185 - 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
