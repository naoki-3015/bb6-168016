Require Import Arith Lia.

(* NUM71X factored numeral identities (chunk 13). *)
Lemma NUM71X170 : 52464894124 = 2 * 26232447060 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
