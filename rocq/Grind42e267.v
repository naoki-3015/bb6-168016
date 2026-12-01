Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 96). *)
Lemma NUM74X288 : 1536118024 = S 1536118023.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
