Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 223). *)
Lemma NUM72X374 : 71342133 = 71342132 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
