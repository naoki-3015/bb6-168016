Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 170). *)
Lemma NUM72X724 : 242752929 = 2 * 121376463 + 3.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
