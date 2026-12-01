Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 117). *)
Lemma NUM74X280 : 1063064056 = 2 * 531532026 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
