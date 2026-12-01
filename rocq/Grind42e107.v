Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 195). *)
Lemma NUM74X569 : 141986626 = 141986628 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
