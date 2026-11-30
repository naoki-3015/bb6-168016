Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 181). *)
Lemma NUM72X1303 : 200913045 = S (S 200913043).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
