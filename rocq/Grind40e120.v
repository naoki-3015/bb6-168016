Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 206). *)
Lemma NUM72X365 : 107965018 = 2 * 53982507 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
