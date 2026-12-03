Require Import Arith Lia.

(* NUM78X factored numeral identities (chunk 995). *)
Lemma NUM78X4344 : 64470259 = 2 * 20776180 + 22917899.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
