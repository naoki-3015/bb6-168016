Require Import Arith Lia.

(* NUM72X factored numeral identities (chunk 165). *)
Lemma NUM72X727 : 242752937 = 242752936 + 1.
Proof.
  cbn [Nat.of_num_uint Nat.of_uint Nat.of_uint_acc].
  try (rewrite !Nat.tail_mul_spec).
  nia.
Qed.
