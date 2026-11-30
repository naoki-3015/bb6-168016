Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 207). *)
Lemma NUM72X367 : 107965018 = S 107965017.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
