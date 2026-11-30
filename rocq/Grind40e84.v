Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 174). *)
Lemma NUM72X159 : 229357601 = 229357603 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
