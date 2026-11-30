Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 201). *)
Lemma NUM72X1164 : 108057423 = 108057425 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
