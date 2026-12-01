Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 93). *)
Lemma NUM74X289 : 1536118025 = S (S 1536118023).
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
