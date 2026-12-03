Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 459). *)
Lemma NUM78X757 : 1084211910 = 2 * 542105953 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
