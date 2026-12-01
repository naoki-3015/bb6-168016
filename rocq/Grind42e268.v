Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 97). *)
Lemma NUM74X284 : 1536118022 = 1536118024 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
