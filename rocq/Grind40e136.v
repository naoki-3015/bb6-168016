Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 220). *)
Lemma NUM72X772 : 77533390 = 77533392 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
