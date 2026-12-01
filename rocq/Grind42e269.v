Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 98). *)
Lemma NUM74X285 : 1536118020 = 1536118022 - 2.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
