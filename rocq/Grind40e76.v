Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 167). *)
Lemma NUM72X717 : 242752933 = 242752935 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
