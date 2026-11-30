Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 120). *)
Lemma NUM72X1161 : 1055653977 = 1055653979 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
