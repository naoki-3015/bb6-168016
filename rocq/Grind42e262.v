Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 91). *)
Lemma NUM74X578 : 2126128116 = 2 * 1063064056 + 4.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
