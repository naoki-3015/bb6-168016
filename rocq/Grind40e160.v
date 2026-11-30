Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 242). *)
Lemma NUM72X1001 : 59395066 = 2 * 6718129 + 45958808.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
