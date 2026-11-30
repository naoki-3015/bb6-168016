Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 159). *)
Lemma NUM72X376 : 273761859 = 273761861 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
