Require Import Arith Lia.

(* NUM74X factored numeral identities (chunk 230). *)
Lemma NUM74X974 : 70308109 = 70308108 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
