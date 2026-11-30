Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 264). *)
Lemma NUM72X270 : 45147278 = 2 * 22573637 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
